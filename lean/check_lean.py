#!/usr/bin/env python3
"""Standalone audit and multi-kernel replay verifier for the EGZ3D Lean 4 formalization.

Checks source hygiene (zero `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx`,
`unsafe`, or `@[implemented_by]`/`@[extern]`), runs `lake --wfail build EGZ3D`,
verifies `#print axioms` for every public theorem, exports the closed proof terms via
`leanexport`, audits the NDJSON export closure, and replays it independently through
`leanchecker`, `leanchecker-paranoid`, optional `leanchecker --fresh`, and Rust `nanoda_bin`.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "EGZ3D.Audit"
EXPORT_TARGETS = (
    "EGZ3D.Audit.verified_bundle",
    "EGZ3D.Audit.verified_counts_bundle",
    "EGZ3D.Audit.statement_rfl",
    "EGZ3D.Audit.akw12_spec_rfl",
    "EGZ3D.Audit.planar_continuous_spec_rfl",
    "EGZ3D.Audit.planar_half_int_spec_rfl",
    "EGZ3D.Audit.planar_discrete_spec_rfl",
    "EGZ3D.Audit.vertex_absorption_spec_rfl",
    "EGZ3D.Audit.lattice_certificates_spec_rfl",
    "EGZ3D.Audit.local_stability_spec_rfl",
    "EGZ3D.AKW12Models.akw12_pairwise_inequiv",
    "EGZ3D.AKW12Models.akw12_models_verified",
    "EGZ3D.AKW12Models.akw12_valid_counts_eq",
    "EGZ3D.AKW12Models.akw12_all_42_enumerated_valid",
    "EGZ3D.AKW12Models.akw12_vertex_and_lattice_stats",
    "EGZ3D.PlanarCapacitated.planar_L7_continuous",
    "EGZ3D.PlanarCapacitated.planar_L7_half_integer",
    "EGZ3D.PlanarCapacitated.planar_L7_nonD_count",
    "EGZ3D.PlanarCapacitated.hollow_polygon_chord_classification",
    "EGZ3D.PlanarCapacitated.five_lattice_points_midpoint_pigeonhole",
    "EGZ3D.PlanarCapacitated.width_one_planar_mass_bound",
    "EGZ3D.PlanarCapacitated.marker_replacement_strict_increase",
    "EGZ3D.PlanarCapacitated.planar_discrete_core",
    "EGZ3D.AbsorptionAndLocal.vertex_absorption",
    "EGZ3D.AbsorptionAndLocal.deleted_pile_two_point_no_witness",
    "EGZ3D.AbsorptionAndLocal.height_noise_99_100_has_witness",
    "EGZ3D.AbsorptionAndLocal.tiny_height_noise_no_witness",
    "EGZ3D.AbsorptionAndLocal.half_weight_27_instances_have_witness",
    "EGZ3D.AbsorptionAndLocal.partial_replacement_before_no_witness",
    "EGZ3D.AbsorptionAndLocal.partial_replacement_after_has_witness",
    "EGZ3D.AbsorptionAndLocal.lattice_certificates",
    "EGZ3D.AbsorptionAndLocal.general_deficit_absorption_lemma",
    "EGZ3D.AbsorptionAndLocal.prism_p_hollow_lower_bound",
    "EGZ3D.AbsorptionAndLocal.local_stability_core",
)
AXIOM_CHECK_TARGETS = EXPORT_TARGETS
FORBIDDEN_PATTERN = re.compile(
    r"\b(?:sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\s|@\[(?:implemented_by|extern)\b"
)
AXIOM_LINE_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
NO_AXIOM_LINE_RE = re.compile(r"'([^']+)' does not depend on any axioms")


def build_base_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    env.setdefault("LEAN_NUM_THREADS", "1")
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f"command -v {name} || true" for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def scan_sources(root: Path) -> tuple[int, int, dict[str, int]]:
    files = [root / "EGZ3D.lean", *sorted((root / "EGZ3D").rglob("*.lean"))]
    total_lines = 0
    per_file: dict[str, int] = {}
    hits: list[str] = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        total_lines += len(lines)
        per_file[str(path.relative_to(root))] = len(lines)
        for lineno, line in enumerate(lines, start=1):
            if FORBIDDEN_PATTERN.search(line):
                hits.append(f"{path.relative_to(root)}:{lineno}: {line.strip()}")
    if hits:
        preview = "\n".join(hits[:20])
        raise RuntimeError(f"Forbidden Lean constructs found ({len(hits)} hits):\n{preview}")
    return len(files), total_lines, per_file


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> dict[str, list[str]]:
    snippet_lines = ["import EGZ3D"]
    for target in AXIOM_CHECK_TARGETS:
        snippet_lines.append(f"#print axioms {target}")
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for m in AXIOM_LINE_RE.finditer(proc.stdout):
        name, raw_ax = m.group(1), m.group(2).strip()
        reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
    for m0 in NO_AXIOM_LINE_RE.finditer(proc.stdout):
        reported[m0.group(1)] = []
    missing = [t for t in AXIOM_CHECK_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def write_gzip_archive(src: Path, dest: Path) -> str:
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    with src.open("rb") as inp, dest.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=5) as gz:
            while chunk := inp.read(1 << 20):
                gz.write(chunk)
    with dest.open("rb") as out:
        while chunk := out.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true", help="Skip `lake --wfail build EGZ3D`.")
    parser.add_argument("--fresh", action="store_true", help="Also run `lake env leanchecker --fresh EGZ3D.Audit`.")
    parser.add_argument("--allow-missing-nanoda", action="store_true", help="Skip `nanoda_bin` if missing.")
    parser.add_argument("--threads", type=int, default=2, help="Thread count passed to `nanoda_bin`.")
    parser.add_argument("--archive", type=Path, help="Optional `.ndjson.gz` destination for the proof export.")
    parser.add_argument("--json-out", type=Path, help="Optional path to write a JSON audit report.")
    return parser.parse_args()


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parse_args()
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()

    env = build_base_env()
    bins = resolve_lake_binaries(root, env)
    for required in ("lean", "leanexport", "leanchecker"):
        if required not in bins:
            raise FileNotFoundError(f"Required Lean binary `{required}` not found in `lake env`")

    file_count, total_lines, per_file = scan_sources(root)
    print(f"[1/6] Source audit OK: {file_count} files, {total_lines} lines, 0 forbidden constructs")

    t_build0 = time.monotonic()
    if args.skip_build:
        print("[2/6] Build skipped (--skip-build)")
        build_seconds = 0.0
    else:
        run_checked([str(bins["lake"]), "--wfail", "build", "EGZ3D"], root, env, "lake --wfail build")
        build_seconds = round(time.monotonic() - t_build0, 2)
        print(f"[2/6] `lake --wfail build EGZ3D` exited 0 (0 warnings) in {build_seconds:.2f}s")

    axioms_map = check_print_axioms(root, env, bins["lake"])
    print("[3/6] `#print axioms` OK:")
    for name in AXIOM_CHECK_TARGETS:
        print(f"      - {name}: {axioms_map[name]}")

    report: dict[str, object] = {
        "file_count": file_count,
        "total_lines": total_lines,
        "per_file_lines": per_file,
        "build_seconds": build_seconds,
        "axioms": axioms_map,
    }

    with tempfile.TemporaryDirectory(prefix="egz3d-lean-") as tmp:
        workdir = Path(tmp)
        ndjson_path = workdir / "egz3d.ndjson"
        t_exp0 = time.monotonic()
        with ndjson_path.open("wb") as out:
            subprocess.run(
                [str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                cwd=root,
                env=env,
                stdout=out,
                check=True,
            )
        summary = audit_ndjson_export(ndjson_path, EXPORT_TARGETS)
        summary["export_seconds"] = round(time.monotonic() - t_exp0, 2)
        report["export"] = summary
        print(
            "[4/6] `leanexport` OK: "
            f"{summary['bytes']} bytes, {summary['total_exported_decls']} declarations, "
            f"axioms={summary['axioms']}, sha256={summary['sha256']}"
        )

        t_lc0 = time.monotonic()
        lc_out = run_checked(
            [str(bins["leanchecker"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker --from-export",
        )
        lc_sec = round(time.monotonic() - t_lc0, 2)
        lc_line = lc_out.strip().splitlines()[-1] if lc_out.strip() else "exit 0"
        print(f"[5/6] `leanchecker --from-export` ({lc_sec:.2f}s): {lc_line}")
        report["leanchecker_from_export"] = lc_line
        report["leanchecker_seconds"] = lc_sec

        if "leanchecker-paranoid" in bins:
            t_lcp0 = time.monotonic()
            lcp_out = run_checked(
                [str(bins["leanchecker-paranoid"]), "--from-export", str(ndjson_path)],
                root,
                env,
                "leanchecker-paranoid --from-export",
            )
            lcp_sec = round(time.monotonic() - t_lcp0, 2)
            lcp_line = lcp_out.strip().splitlines()[-1] if lcp_out.strip() else "exit 0"
            print(f"      `leanchecker-paranoid --from-export` ({lcp_sec:.2f}s): {lcp_line}")
            report["leanchecker_paranoid_from_export"] = lcp_line
            report["leanchecker_paranoid_seconds"] = lcp_sec

        if args.fresh:
            t_fr0 = time.monotonic()
            run_checked(
                [str(bins["lake"]), "env", str(bins["leanchecker"]), "--fresh", MAIN_MODULE],
                root,
                env,
                "lake env leanchecker --fresh",
            )
            fr_sec = round(time.monotonic() - t_fr0, 2)
            print(f"      `lake env leanchecker --fresh {MAIN_MODULE}` ({fr_sec:.2f}s): exit 0")
            report["leanchecker_fresh"] = "exit 0"
            report["leanchecker_fresh_seconds"] = fr_sec

        if "nanoda_bin" in bins:
            cfg_path = workdir / "nanoda_config.json"
            cfg_path.write_text(
                json.dumps(
                    {
                        "export_file_path": str(ndjson_path),
                        "permitted_axioms": sorted(ALLOWED_AXIOMS),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "pp_to_stdout": True,
                        "print_success_message": True,
                        "num_threads": args.threads,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            t_nan0 = time.monotonic()
            nanoda_out = run_checked([str(bins["nanoda_bin"]), str(cfg_path)], root, env, "nanoda_bin")
            nan_sec = round(time.monotonic() - t_nan0, 2)
            last_line = nanoda_out.strip().splitlines()[-1] if nanoda_out.strip() else "exit 0"
            print(f"[6/6] `nanoda_bin` ({nan_sec:.2f}s): {last_line}")
            report["nanoda_bin"] = last_line
            report["nanoda_seconds"] = nan_sec
        elif args.allow_missing_nanoda:
            print("[6/6] `nanoda_bin` skipped (--allow-missing-nanoda and binary not found)")
        else:
            raise FileNotFoundError("`nanoda_bin` not found in `lake env`")

        if args.archive:
            gz_sha = write_gzip_archive(ndjson_path, args.archive.resolve())
            print(f"      Wrote archive {args.archive} (sha256={gz_sha})")
            report["archive_sha256"] = gz_sha

    elapsed = time.monotonic() - t0
    report["elapsed_seconds"] = round(elapsed, 2)
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL CHECKS PASSED in {elapsed:.1f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
