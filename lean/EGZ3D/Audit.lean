module

public import EGZ3D.SpecGate
public import EGZ3D.AKW12Models
public import EGZ3D.PlanarCapacitated
public import EGZ3D.AbsorptionAndLocal

@[expose] public section

namespace EGZ3D.Audit

open EGZ3D.SpecGate

/-!
# Audit & `rfl` Spec-Gate Locks for EGZ3D

Every top-level specification in `EGZ3D.SpecGate` is locked definitionally (`rfl`)
to its expanded statement and bound to its pure-kernel proof term in `verified_bundle`.
-/

/-- Definitional lock on the combined main certificate specification. -/
theorem statement_rfl :
    MainCertificateStatement =
      (AKW12ModelsStatement ∧
       PlanarL7ContinuousStatement ∧
       PlanarL7HalfIntegerStatement ∧
       PlanarDiscreteCoreStatement ∧
       VertexAbsorptionStatement ∧
       LatticeCertificatesStatement ∧
       LocalStabilityCoreStatement) := rfl

/-- Definitional lock on the Section 4.1 AKW 12-model exhaustion theorem. -/
theorem akw12_spec_rfl :
    (EGZ3D.AKW12Models.akw12_models_verified : AKW12ModelsStatement) =
      EGZ3D.AKW12Models.akw12_models_verified := rfl

/-- Definitional lock on the Section 3 continuous planar capacitated theorem. -/
theorem planar_continuous_spec_rfl :
    (EGZ3D.PlanarCapacitated.planar_L7_continuous : PlanarL7ContinuousStatement) =
      EGZ3D.PlanarCapacitated.planar_L7_continuous := rfl

/-- Definitional lock on the Section 3 half-integer planar capacitated theorem. -/
theorem planar_half_int_spec_rfl :
    (EGZ3D.PlanarCapacitated.planar_L7_half_integer : PlanarL7HalfIntegerStatement) =
      EGZ3D.PlanarCapacitated.planar_L7_half_integer := rfl

/-- Definitional lock on the Section 3 discrete geometric core. -/
theorem planar_discrete_spec_rfl :
    (EGZ3D.PlanarCapacitated.planar_discrete_core : PlanarDiscreteCoreStatement) =
      EGZ3D.PlanarCapacitated.planar_discrete_core := rfl

/-- Definitional lock on Section 5.4 Gain-`≥ 3/2` Vertex Absorption. -/
theorem vertex_absorption_spec_rfl :
    (EGZ3D.AbsorptionAndLocal.vertex_absorption : VertexAbsorptionStatement) =
      EGZ3D.AbsorptionAndLocal.vertex_absorption := rfl

/-- Definitional lock on exact lattice witness/counterexample certificates. -/
theorem lattice_certificates_spec_rfl :
    (EGZ3D.AbsorptionAndLocal.lattice_certificates : LatticeCertificatesStatement) =
      EGZ3D.AbsorptionAndLocal.lattice_certificates := rfl

/-- Definitional lock on Section 2 & Section 7 local stability, deficit absorption & lower bound. -/
theorem local_stability_spec_rfl :
    (EGZ3D.AbsorptionAndLocal.local_stability_core : LocalStabilityCoreStatement) =
      EGZ3D.AbsorptionAndLocal.local_stability_core := rfl

/-- Combined verified certificate theorem bundle. -/
theorem verified_bundle : MainCertificateStatement :=
  ⟨EGZ3D.AKW12Models.akw12_models_verified,
   EGZ3D.PlanarCapacitated.planar_L7_continuous,
   EGZ3D.PlanarCapacitated.planar_L7_half_integer,
   EGZ3D.PlanarCapacitated.planar_discrete_core,
   EGZ3D.AbsorptionAndLocal.vertex_absorption,
   EGZ3D.AbsorptionAndLocal.lattice_certificates,
   EGZ3D.AbsorptionAndLocal.local_stability_core⟩

/-- Exact cardinality & enumeration certificates complementing `verified_bundle`. -/
theorem verified_counts_bundle :
    EGZ3D.AKW12Models.akw12ValidCounts = [0, 0, 6, 3, 0, 1, 0, 12, 0, 9, 1, 10] ∧
    sumNat EGZ3D.AKW12Models.akw12ValidCounts = 42 ∧
    EGZ3D.PlanarCapacitated.countHalfIntNonDConfigs = 2133 :=
  ⟨EGZ3D.AKW12Models.akw12_valid_counts_eq.1,
   EGZ3D.AKW12Models.akw12_valid_counts_eq.2,
   EGZ3D.PlanarCapacitated.planar_L7_nonD_count⟩

end EGZ3D.Audit

#print axioms EGZ3D.AKW12Models.akw12_pairwise_inequiv
#print axioms EGZ3D.AKW12Models.akw12_models_verified
#print axioms EGZ3D.AKW12Models.akw12_valid_counts_eq
#print axioms EGZ3D.AKW12Models.akw12_all_42_enumerated_valid
#print axioms EGZ3D.AKW12Models.akw12_vertex_and_lattice_stats

#print axioms EGZ3D.PlanarCapacitated.planar_L7_continuous
#print axioms EGZ3D.PlanarCapacitated.planar_L7_half_integer
#print axioms EGZ3D.PlanarCapacitated.planar_L7_nonD_count
#print axioms EGZ3D.PlanarCapacitated.hollow_polygon_chord_classification
#print axioms EGZ3D.PlanarCapacitated.five_lattice_points_midpoint_pigeonhole
#print axioms EGZ3D.PlanarCapacitated.width_one_planar_mass_bound
#print axioms EGZ3D.PlanarCapacitated.marker_replacement_strict_increase
#print axioms EGZ3D.PlanarCapacitated.planar_discrete_core

#print axioms EGZ3D.AbsorptionAndLocal.vertex_absorption
#print axioms EGZ3D.AbsorptionAndLocal.deleted_pile_two_point_no_witness
#print axioms EGZ3D.AbsorptionAndLocal.height_noise_99_100_has_witness
#print axioms EGZ3D.AbsorptionAndLocal.tiny_height_noise_no_witness
#print axioms EGZ3D.AbsorptionAndLocal.half_weight_27_instances_have_witness
#print axioms EGZ3D.AbsorptionAndLocal.partial_replacement_before_no_witness
#print axioms EGZ3D.AbsorptionAndLocal.partial_replacement_after_has_witness
#print axioms EGZ3D.AbsorptionAndLocal.lattice_certificates
#print axioms EGZ3D.AbsorptionAndLocal.general_deficit_absorption_lemma
#print axioms EGZ3D.AbsorptionAndLocal.prism_p_hollow_lower_bound
#print axioms EGZ3D.AbsorptionAndLocal.local_stability_core

#print axioms EGZ3D.Audit.statement_rfl
#print axioms EGZ3D.Audit.akw12_spec_rfl
#print axioms EGZ3D.Audit.planar_continuous_spec_rfl
#print axioms EGZ3D.Audit.planar_half_int_spec_rfl
#print axioms EGZ3D.Audit.planar_discrete_spec_rfl
#print axioms EGZ3D.Audit.vertex_absorption_spec_rfl
#print axioms EGZ3D.Audit.lattice_certificates_spec_rfl
#print axioms EGZ3D.Audit.local_stability_spec_rfl
#print axioms EGZ3D.Audit.verified_bundle
#print axioms EGZ3D.Audit.verified_counts_bundle
