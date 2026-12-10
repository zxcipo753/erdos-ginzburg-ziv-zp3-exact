module

public import EGZ3D.SpecGate

@[expose] public section

namespace EGZ3D.AKW12Certs

open EGZ3D.SpecGate

structure ConeBoundCert where
  scale : Int
  weights : List Int
deriving Repr

structure PolytopeCert where
  minX : Int
  maxX : Int
  minY : Int
  maxY : Int
  minZ : Int
  maxZ : Int
  boxCerts : List ConeBoundCert
  vertexFuncs : List Pt3
  facetTriples : List (Pt3 × Pt3 × Pt3)
  facetBlockers : List Pt3
deriving Repr

structure PrismWitnessData where
  r1 : Pt3
  r2 : Pt3
  w : Pt3
  shift : Pt2
  v1 : Pt3
  v2 : Pt3
  v3 : Pt3
  b12 : Pt3
  c12 : Pt3
  b13 : Pt3
  c13 : Pt3
  b23 : Pt3
  c23 : Pt3
  u : Pt3
deriving Repr

inductive ElimWit where
  | col3 (a b : Nat)
  | nontrap4 (a b c : Nat)
  | cop5 (a b c d : Nat)
deriving Repr

inductive CoverPiece where
  | line (a b : Nat) (pts : List Nat)
  | plane (a b c : Nat) (pts : List Nat)
  | single (p : Nat)
deriving Repr

inductive CertTree where
  | small
  | valid (w : PrismWitnessData)
  | cover (pieces : List CoverPiece)
  | branch (pivot : Nat) (elims : List (Nat × ElimWit)) (left right : CertTree)
deriving Repr

def polyCert01 : PolytopeCert :=
  { minX := 0, maxX := 3, minY := -1, maxY := 2, minZ := 0, maxZ := 3
    boxCerts := [{ scale := 1, weights := [0, 0, 0, 1, 0] }, { scale := 1, weights := [1, 0, 1, 0, 0] }, { scale := 3, weights := [1, 0, 0, 2, 1] }, { scale := 3, weights := [1, 1, 2, 0, 0] }, { scale := 1, weights := [0, 0, 0, 0, 1] }, { scale := 1, weights := [0, 1, 0, 0, 0] }]
    vertexFuncs := [(-2, 3, -2), (-2, 3, 0), (1, 0, -1), (1, 0, 1), (1, -3, 0), (1, -3, 2)]
    facetTriples := [((3, 1, 0), (3, 2, 3), (0, -1, 0)), ((0, 1, 3), (3, 2, 3), (0, 0, 3)), ((0, 0, 0), (0, 1, 3), (3, 1, 0)), ((0, 0, 0), (0, 1, 3), (0, -1, 0)), ((0, 0, 0), (3, 1, 0), (0, -1, 0))]
    facetBlockers := [(1, 0, 1), (1, 1, 3), (1, 1, 2), (0, 0, 1), (1, 0, 0)] }

def validSets01 : List (List Nat) := []

def certTree01 : CertTree :=
  .branch 0 []
    (.branch 6 []
      (.branch 7 [(11, .col3 0 7), (13, .col3 0 7)]
        (.branch 5 []
          (.cover [.plane 0 1 2 [1, 2, 3, 4], .line 5 8 [8, 10, 12], .single 9])
          (.cover [.plane 1 2 6 [1, 2, 3, 4], .line 5 8 [8, 10, 12], .single 9]))
        (.branch 1 [(12, .nontrap4 0 1 6)]
          (.branch 5 [(2, .nontrap4 0 1 5), (3, .nontrap4 0 1 5)]
            (.branch 13 [(8, .nontrap4 1 5 13), (10, .nontrap4 1 5 13), (11, .col3 0 13)]
              (.small)
              (.cover [.plane 5 8 9 [8, 9, 10, 11], .single 4]))
            (.cover [.plane 1 2 8 [2, 3, 4, 8, 9], .plane 0 6 7 [10, 11, 13]]))
          (.branch 3 []
            (.branch 4 [(2, .col3 3 4), (5, .nontrap4 0 3 4)]
              (.cover [.plane 0 3 7 [9, 11, 13], .line 5 8 [8, 10, 12]])
              (.cover [.plane 2 5 6 [2, 5, 8, 10, 12], .plane 0 3 7 [9, 11, 13]]))
            (.cover [.plane 2 5 6 [2, 5, 8, 10, 12], .line 0 7 [11, 13], .single 4, .single 9]))))
      (.cover [.plane 0 1 2 [1, 2, 3, 4, 5], .line 0 7 [7, 11, 13], .line 5 8 [8, 10, 12], .single 9]))
    (.branch 11 []
      (.branch 13 [(7, .col3 11 13)]
        (.branch 6 []
          (.branch 9 []
            (.branch 4 [(5, .nontrap4 4 9 13), (12, .nontrap4 4 11 13)]
              (.cover [.plane 1 2 8 [1, 2, 3, 8], .single 10])
              (.branch 1 []
                (.cover [.plane 1 5 8 [5, 8, 10, 12], .line 1 2 [2, 3]])
                (.cover [.plane 2 5 6 [2, 5, 8, 10, 12], .single 3])))
            (.cover [.plane 1 2 10 [1, 2, 3, 4, 10], .line 5 8 [5, 8, 12]]))
          (.cover [.plane 1 2 8 [1, 2, 3, 4, 8, 9], .line 5 8 [5, 10, 12]]))
        (.cover [.plane 1 2 6 [1, 2, 3, 4, 6, 7], .plane 5 8 9 [5, 8, 9, 10, 12]]))
      (.cover [.plane 1 2 6 [1, 2, 3, 4, 6, 7], .line 5 8 [5, 8, 10, 12], .single 9, .single 13]))

def polyCert02 : PolytopeCert :=
  { minX := 0, maxX := 4, minY := -1, maxY := 2, minZ := 0, maxZ := 2
    boxCerts := [{ scale := 1, weights := [0, 1, 0, 0, 0] }, { scale := 1, weights := [0, 0, 1, 2, 0] }, { scale := 2, weights := [1, 1, 0, 1, 0] }, { scale := 2, weights := [0, 0, 1, 1, 1] }, { scale := 1, weights := [1, 0, 0, 0, 0] }, { scale := 1, weights := [0, 0, 0, 0, 1] }]
    vertexFuncs := [(-2, 4, -3), (-2, 4, -1), (0, 2, -2), (0, 2, 0), (0, -2, 0), (0, -2, 2)]
    facetTriples := [((0, 0, 0), (4, 1, 0), (0, -1, 0)), ((0, 0, 0), (0, 1, 2), (0, -1, 0)), ((0, 0, 0), (0, 1, 2), (4, 1, 0)), ((4, 1, 0), (4, 2, 2), (0, -1, 0)), ((0, 1, 2), (4, 2, 2), (0, 0, 2))]
    facetBlockers := [(1, 0, 0), (0, 0, 1), (2, 1, 1), (1, 0, 1), (1, 1, 2)] }

def validSets02 : List (List Nat) := []

def certTree02 : CertTree :=
  .branch 8 []
    (.branch 2 []
      (.branch 4 [(0, .col3 2 4)]
        (.branch 9 [(12, .col3 4 9)]
          (.branch 3 [(1, .col3 2 3), (6, .col3 3 8)]
            (.branch 13 [(7, .nontrap4 3 4 13), (10, .col3 3 13), (11, .col3 8 13)]
              (.small)
              (.cover [.plane 1 4 5 [5, 7, 10], .single 11]))
            (.cover [.plane 1 4 5 [1, 5, 7, 10], .line 8 11 [11, 13], .single 6]))
          (.cover [.plane 0 3 6 [3, 6, 10, 11, 12, 13], .plane 1 4 5 [1, 5, 7]]))
        (.cover [.plane 0 3 6 [0, 3, 6, 10, 11, 12, 13], .line 1 5 [1, 5], .single 7, .single 9]))
      (.cover [.plane 0 3 6 [0, 3, 6, 10, 11, 12, 13], .plane 1 4 5 [1, 4, 5, 7], .single 9]))
    (.branch 10 []
      (.branch 1 []
        (.branch 2 [(3, .col3 1 2)]
          (.cover [.plane 0 2 6 [0, 4, 6, 7], .plane 1 2 9 [9, 13], .plane 2 5 10 [5, 11, 12]])
          (.cover [.plane 0 3 6 [0, 3, 6, 11, 12, 13], .plane 1 4 5 [4, 5, 7], .single 9]))
        (.cover [.plane 0 3 6 [0, 3, 6, 11, 12, 13], .line 4 7 [4, 7], .single 2, .single 5, .single 9]))
      (.branch 1 []
        (.branch 2 [(3, .col3 1 2)]
          (.branch 5 []
            (.branch 12 [(0, .nontrap4 1 5 12)]
              (.branch 4 [(9, .col3 4 12)]
                (.branch 7 []
                  (.branch 13 []
                    (.branch 6 [(11, .nontrap4 6 12 13)]
                      (.small)
                      (.small))
                    (.small))
                  (.small))
                (.cover [.plane 1 5 9 [9, 11, 13], .single 6, .single 7]))
              (.cover [.plane 0 2 6 [0, 4, 6, 7], .plane 1 5 9 [9, 11, 13]]))
            (.cover [.plane 0 2 6 [0, 4, 6, 7], .line 1 9 [9, 13], .single 11, .single 12]))
          (.branch 9 [(13, .col3 1 9)]
            (.branch 4 [(12, .col3 4 9)]
              (.branch 0 []
                (.branch 3 []
                  (.branch 6 [(11, .nontrap4 0 3 6)]
                    (.small)
                    (.small))
                  (.small))
                (.small))
              (.cover [.plane 0 3 6 [0, 3, 6, 11, 12], .single 5, .single 7]))
            (.cover [.plane 0 3 6 [0, 3, 6, 11, 12, 13], .single 4, .single 5, .single 7])))
        (.branch 2 []
          (.branch 4 [(0, .col3 2 4)]
            (.branch 9 [(12, .col3 4 9)]
              (.branch 3 []
                (.branch 7 [(13, .nontrap4 3 4 7)]
                  (.small)
                  (.small))
                (.small))
              (.cover [.plane 0 3 6 [3, 6, 11, 12, 13], .single 5, .single 7]))
            (.cover [.plane 0 3 6 [0, 3, 6, 11, 12, 13], .single 5, .single 7, .single 9]))
          (.cover [.plane 0 3 6 [0, 3, 6, 11, 12, 13], .single 4, .single 5, .single 7, .single 9]))))

def polyCert03 : PolytopeCert :=
  { minX := 0, maxX := 2, minY := 0, maxY := 2, minZ := 0, maxZ := 3
    boxCerts := [{ scale := 1, weights := [0, 0, 0, 0, 1, 0] }, { scale := 1, weights := [0, 1, 0, 0, 0, 0] }, { scale := 1, weights := [0, 0, 0, 0, 0, 1] }, { scale := 1, weights := [1, 0, 0, 0, 0, 0] }, { scale := 2, weights := [0, 0, 0, 1, 1, 1] }, { scale := 2, weights := [1, 1, 1, 0, 0, 0] }]
    vertexFuncs := [(0, 0, -2), (-2, -2, 2), (0, 2, -2), (-2, 0, 2), (2, 0, -2), (0, -2, 2), (2, 2, -2), (0, 0, 2)]
    facetTriples := [((0, 2, 1), (0, 2, 2), (2, 2, 2)), ((2, 0, 1), (2, 0, 2), (2, 2, 2)), ((0, 0, 1), (0, 2, 2), (2, 0, 2)), ((0, 0, 0), (0, 2, 1), (2, 0, 1)), ((0, 0, 0), (0, 0, 1), (0, 2, 1)), ((0, 0, 0), (0, 0, 1), (2, 0, 1))]
    facetBlockers := [(1, 2, 2), (2, 1, 2), (1, 1, 2), (1, 1, 1), (0, 1, 1), (1, 0, 1)] }

def validSets03 : List (List Nat) := [[0, 1, 3, 4, 5, 6, 7, 8, 11], [0, 1, 2, 6, 7, 8, 9, 10, 11], [0, 2, 3, 5, 7, 8, 9, 11, 12], [1, 2, 4, 5, 6, 8, 10, 11, 13], [2, 3, 4, 5, 6, 7, 11, 12, 13], [2, 5, 6, 7, 8, 9, 10, 12, 13]]

def certTree03 : CertTree :=
  .branch 0 []
    (.branch 4 [(2, .col3 0 4)]
      (.branch 10 [(5, .col3 0 10), (7, .col3 4 10)]
        (.branch 12 [(6, .col3 0 12), (8, .col3 4 12), (11, .col3 10 12)]
          (.small)
          (.cover [.plane 3 6 8 [3, 6, 8, 9, 11, 13], .single 1]))
        (.branch 12 [(6, .col3 0 12), (8, .col3 4 12)]
          (.cover [.plane 1 5 7 [1, 5, 7, 9, 11, 13], .single 3])
          (.branch 1 []
            (.branch 5 [(9, .col3 1 5)]
              (.branch 7 [(13, .col3 1 7)]
                (.branch 3 []
                  (.branch 6 []
                    (.branch 8 []
                      (.branch 11 []
                        (.valid { r1 := (0, 0, -1), r2 := (-1, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 2), v2 := (0, 0, 0), v3 := (0, 2, 2), b12 := (1, 0, 1), c12 := (1, 1, 1), b13 := (1, 1, 2), c13 := (1, 2, 2), b23 := (0, 0, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                        (.small))
                      (.small))
                    (.small))
                  (.small))
                (.cover [.plane 0 3 5 [3, 8, 13], .single 6, .single 11]))
              (.cover [.plane 3 6 8 [3, 6, 8, 9, 11, 13], .single 7]))
            (.cover [.plane 3 6 8 [3, 6, 8, 9, 11, 13], .single 5, .single 7]))))
      (.branch 10 [(5, .col3 0 10)]
        (.branch 6 [(12, .col3 0 6)]
          (.branch 9 [(3, .col3 6 9)]
            (.branch 11 [(13, .col3 9 11)]
              (.branch 1 []
                (.branch 2 []
                  (.branch 7 []
                    (.branch 8 []
                      (.valid { r1 := (-1, -1, 1), r2 := (0, 1, 0), w := (0, 0, -1), shift := (1, 0), v1 := (2, 0, 1), v2 := (0, 0, 1), v3 := (1, 2, 2), b12 := (0, 0, 0), c12 := (2, 0, 2), b13 := (1, 1, 1), c13 := (2, 1, 2), b23 := (0, 1, 1), c23 := (1, 1, 2), u := (1, 0, 1) })
                      (.small))
                    (.small))
                  (.small))
                (.small))
              (.cover [.plane 0 1 6 [1, 7, 13], .single 2, .single 8]))
            (.cover [.plane 1 2 7 [1, 2, 3, 7, 8, 13], .single 11]))
          (.cover [.plane 1 2 7 [1, 2, 3, 7, 8, 13], .line 10 11 [11, 12], .single 9]))
        (.branch 12 [(6, .col3 0 12)]
          (.branch 3 []
            (.branch 2 [(1, .col3 2 3)]
              (.branch 8 [(13, .col3 3 8)]
                (.branch 9 []
                  (.branch 5 []
                    (.branch 7 []
                      (.branch 11 []
                        (.valid { r1 := (-1, -1, 2), r2 := (1, 1, -1), w := (0, 1, 0), shift := (0, 0), v1 := (0, 0, 0), v2 := (1, 1, 2), v3 := (2, 2, 2), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (0, 2, 1), c13 := (2, 0, 1), b23 := (1, 2, 2), c23 := (2, 1, 2), u := (1, -1, 0) })
                        (.small))
                      (.small))
                    (.small))
                  (.small))
                (.cover [.plane 0 2 9 [9, 11, 13], .single 5, .single 7]))
              (.cover [.plane 1 5 7 [1, 5, 7, 9, 11, 13], .single 8]))
            (.cover [.plane 1 5 7 [1, 5, 7, 9, 11, 13], .single 2, .single 8]))
          (.branch 1 []
            (.cover [.plane 1 2 5 [2, 3, 5, 6, 9], .line 1 7 [7, 13], .single 8, .single 11])
            (.cover [.plane 3 6 8 [3, 6, 8, 9, 11, 13], .single 2, .single 5, .single 7])))))
    (.branch 13 []
      (.branch 1 [(7, .col3 1 13)]
        (.branch 8 [(3, .col3 8 13)]
          (.branch 5 [(9, .col3 1 5)]
            (.branch 4 [(12, .col3 4 8)]
              (.branch 10 []
                (.branch 2 []
                  (.branch 6 []
                    (.branch 11 []
                      (.valid { r1 := (1, 1, -2), r2 := (0, 0, 1), w := (0, -1, 0), shift := (2, -1), v1 := (0, 0, 1), v2 := (1, 1, 1), v3 := (2, 2, 3), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (0, 2, 2), c13 := (2, 0, 2), b23 := (1, 2, 2), c23 := (2, 1, 2), u := (1, -1, 0) })
                      (.small))
                    (.small))
                  (.small))
                (.small))
              (.cover [.plane 0 5 6 [6, 10, 11, 12], .single 2]))
            (.cover [.plane 0 2 6 [2, 4, 6, 12], .line 9 11 [9, 11], .single 10]))
          (.cover [.plane 1 2 5 [2, 3, 5, 6, 9], .line 10 11 [10, 11, 12], .single 4]))
        (.branch 3 [(8, .col3 3 13)]
          (.branch 6 [(9, .col3 3 6)]
            (.branch 4 []
              (.branch 7 [(10, .col3 4 7)]
                (.branch 12 []
                  (.branch 2 []
                    (.branch 5 []
                      (.branch 11 []
                        (.valid { r1 := (1, 1, -1), r2 := (-1, 0, 1), w := (0, 0, 1), shift := (0, 0), v1 := (1, 0, 1), v2 := (2, 2, 2), v3 := (0, 2, 2), b12 := (1, 1, 1), c12 := (2, 1, 2), b13 := (0, 1, 1), c13 := (1, 1, 2), b23 := (0, 2, 1), c23 := (2, 2, 3), u := (1, 0, 1) })
                        (.small))
                      (.small))
                    (.small))
                  (.small))
                (.cover [.plane 0 5 6 [5, 10, 11, 12], .single 2]))
              (.cover [.plane 0 5 6 [5, 10, 11, 12], .single 2, .single 7]))
            (.cover [.plane 0 2 5 [2, 4, 5, 7, 10], .line 9 11 [9, 11], .single 12]))
          (.branch 9 [(11, .col3 9 13)]
            (.branch 10 []
              (.branch 7 [(4, .col3 7 10)]
                (.branch 12 []
                  (.branch 2 []
                    (.branch 5 []
                      (.branch 6 []
                        (.branch 8 []
                          (.valid { r1 := (0, 0, 1), r2 := (-1, 0, 0), w := (0, -1, 0), shift := (-1, 2), v1 := (2, 0, 1), v2 := (2, 2, 3), v3 := (0, 1, 1), b12 := (2, 0, 2), c12 := (2, 2, 2), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (1, 1, 2), c23 := (1, 2, 2), u := (0, 1, 0) })
                          (.small))
                        (.small))
                      (.small))
                    (.small))
                  (.small))
                (.cover [.plane 0 2 6 [2, 4, 6, 8, 12], .single 5]))
              (.cover [.plane 0 2 6 [2, 4, 6, 8, 12], .single 5, .single 7]))
            (.cover [.plane 4 7 8 [4, 7, 8, 10, 11, 12], .single 2, .single 5, .single 6]))))
      (.cover [.plane 1 2 5 [1, 2, 3, 5, 6, 9], .plane 4 7 8 [4, 7, 8, 10, 11, 12]]))

def polyCert04 : PolytopeCert :=
  { minX := 0, maxX := 4, minY := 0, maxY := 4, minZ := 0, maxZ := 2
    boxCerts := [{ scale := 2, weights := [1, 1, 1, 0, 0] }, { scale := 2, weights := [3, 0, 0, 1, 1] }, { scale := 1, weights := [0, 0, 1, 0, 0] }, { scale := 1, weights := [2, 0, 0, 1, 0] }, { scale := 1, weights := [1, 0, 0, 0, 0] }, { scale := 2, weights := [0, 0, 1, 1, 0] }]
    vertexFuncs := [(-2, 0, 0), (2, -2, 0), (2, 0, 2), (-2, 2, 2), (0, 0, 4)]
    facetTriples := [((0, 0, 0), (2, 0, 0), (4, 4, 0)), ((0, 0, 0), (2, 4, 0), (1, 0, 2)), ((0, 0, 0), (2, 0, 0), (1, 0, 2)), ((4, 4, 0), (2, 4, 0), (1, 0, 2)), ((2, 0, 0), (4, 4, 0), (1, 0, 2))]
    facetBlockers := [(1, 1, 0), (1, 1, 1), (1, 0, 1), (2, 2, 1), (2, 1, 1)] }

def validSets04 : List (List Nat) := [[0, 2, 3, 5, 8, 9, 11, 12, 17], [2, 3, 4, 5, 7, 9, 11, 13, 15], [2, 3, 4, 5, 8, 9, 11, 12, 15]]

def certTree04 : CertTree :=
  .branch 3 []
    (.branch 2 [(1, .col3 2 3)]
      (.branch 5 [(6, .col3 3 5)]
        (.branch 9 [(14, .col3 3 9)]
          (.branch 11 [(16, .col3 3 11)]
            (.branch 0 [(7, .nontrap4 0 2 3), (13, .nontrap4 0 3 5)]
              (.branch 8 []
                (.branch 12 [(4, .nontrap4 0 8 12), (10, .col3 8 12), (15, .nontrap4 0 8 12)]
                  (.branch 17 []
                    (.valid { r1 := (0, 0, 1), r2 := (-1, 1, 0), w := (0, -1, 0), shift := (0, 1), v1 := (2, 1, 0), v2 := (1, 0, 2), v3 := (2, 3, 0), b12 := (1, 0, 1), c12 := (2, 1, 1), b13 := (0, 0, 0), c13 := (4, 4, 0), b23 := (1, 1, 1), c23 := (2, 2, 1), u := (1, 1, 0) })
                    (.small))
                  (.cover [.plane 0 2 4 [4, 10, 15, 17]]))
                (.cover [.plane 0 2 4 [4, 10, 15, 17], .single 12]))
              (.branch 17 [(7, .nontrap4 3 9 17), (13, .nontrap4 3 11 17)]
                (.branch 8 []
                  (.branch 12 [(4, .nontrap4 8 12 17), (10, .col3 8 12), (15, .nontrap4 8 12 17)]
                    (.small)
                    (.cover [.plane 0 2 4 [4, 10, 15]]))
                  (.cover [.plane 0 2 4 [4, 10, 15], .single 12]))
                (.branch 4 []
                  (.branch 15 [(10, .col3 4 15)]
                    (.branch 7 [(8, .nontrap4 4 7 15), (12, .nontrap4 4 7 15)]
                      (.branch 13 []
                        (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (3, 0), v1 := (3, 3, 0), v2 := (1, 1, 0), v3 := (1, 0, 2), b12 := (2, 0, 0), c12 := (2, 4, 0), b13 := (2, 1, 1), c13 := (2, 2, 1), b23 := (1, 0, 1), c23 := (1, 1, 1), u := (0, 1, 0) })
                        (.small))
                      (.branch 13 [(8, .nontrap4 4 13 15), (12, .nontrap4 4 13 15)]
                        (.small)
                        (.branch 8 []
                          (.branch 12 []
                            (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (3, 0), v1 := (3, 3, 0), v2 := (1, 1, 0), v3 := (1, 0, 2), b12 := (2, 1, 0), c12 := (2, 3, 0), b13 := (2, 1, 1), c13 := (2, 2, 1), b23 := (1, 0, 1), c23 := (1, 1, 1), u := (0, 1, 0) })
                            (.small))
                          (.small))))
                    (.cover [.plane 2 5 7 [7, 8, 10, 12, 13]]))
                  (.cover [.plane 2 5 7 [7, 8, 10, 12, 13], .single 15]))))
            (.cover [.plane 0 1 4 [0, 4, 7, 8, 10, 12, 13, 15, 16, 17]]))
          (.cover [.plane 0 1 4 [0, 4, 7, 8, 10, 12, 13, 14, 15, 16, 17], .single 11]))
        (.cover [.plane 0 1 4 [0, 4, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17], .single 9, .single 11]))
      (.cover [.plane 0 1 4 [0, 1, 4, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17], .single 5, .single 9, .single 11]))
    (.cover [.plane 0 1 4 [0, 1, 4, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17], .single 2, .single 5, .single 9, .single 11])

def polyCert05 : PolytopeCert :=
  { minX := 0, maxX := 3, minY := 0, maxY := 2, minZ := 0, maxZ := 4
    boxCerts := [{ scale := 4, weights := [2, 3, 1, 0] }, { scale := 4, weights := [1, 0, 2, 3] }, { scale := 2, weights := [0, 1, 1, 0] }, { scale := 2, weights := [1, 0, 0, 1] }, { scale := 1, weights := [0, 1, 0, 0] }, { scale := 1, weights := [1, 0, 1, 1] }]
    vertexFuncs := [(-2, -1, 1), (2, -1, -1), (0, 2, -1), (0, 0, 1)]
    facetTriples := [((0, 0, 0), (1, 2, 0), (3, 2, 4)), ((0, 0, 0), (2, 0, 0), (1, 2, 0)), ((0, 0, 0), (2, 0, 0), (3, 2, 4)), ((2, 0, 0), (1, 2, 0), (3, 2, 4))]
    facetBlockers := [(1, 1, 1), (1, 1, 0), (2, 1, 2), (2, 1, 1)] }

def validSets05 : List (List Nat) := []

def certTree05 : CertTree :=
  .cover [.plane 0 1 3 [0, 1, 3, 5, 6, 8], .single 2, .single 4, .single 7, .single 9]

def polyCert06 : PolytopeCert :=
  { minX := 0, maxX := 3, minY := 0, maxY := 3, minZ := 0, maxZ := 3
    boxCerts := [{ scale := 3, weights := [1, 2, 1, 0, 0] }, { scale := 3, weights := [2, 0, 0, 1, 1] }, { scale := 1, weights := [0, 1, 0, 0, 0] }, { scale := 1, weights := [1, 0, 0, 0, 1] }, { scale := 1, weights := [1, 0, 0, 0, 0] }, { scale := 1, weights := [0, 1, 0, 0, 1] }]
    vertexFuncs := [(-3, 1, 0), (3, -2, 0), (3, 0, 1), (-3, 3, 1), (0, 1, 3)]
    facetTriples := [((0, 0, 0), (2, 0, 0), (3, 3, 0)), ((0, 0, 0), (2, 0, 0), (1, 0, 3)), ((0, 0, 0), (2, 3, 0), (1, 0, 3)), ((2, 0, 0), (3, 3, 0), (1, 0, 3)), ((3, 3, 0), (2, 3, 0), (1, 0, 3))]
    facetBlockers := [(1, 1, 0), (1, 0, 1), (1, 1, 1), (2, 1, 1), (2, 2, 1)] }

def validSets06 : List (List Nat) := [[2, 3, 5, 6, 8, 9, 11, 12, 13]]

def certTree06 : CertTree :=
  .branch 6 []
    (.branch 9 []
      (.branch 11 []
        (.branch 10 []
          (.branch 0 [(5, .col3 0 10), (13, .col3 0 10)]
            (.branch 12 [(1, .nontrap4 0 10 12), (4, .nontrap4 0 6 12), (7, .col3 10 12), (8, .col3 10 12)]
              (.small)
              (.branch 7 [(1, .col3 0 7), (8, .col3 7 10)]
                (.cover [.plane 0 1 2 [2, 3, 4]])
                (.cover [.plane 1 2 8 [1, 2, 3, 4, 8]])))
            (.branch 7 [(8, .col3 7 10), (12, .col3 7 10)]
              (.branch 13 [(1, .nontrap4 7 10 13), (4, .nontrap4 7 9 13), (5, .col3 10 13)]
                (.small)
                (.cover [.plane 1 2 5 [1, 2, 3, 4, 5]]))
              (.branch 13 [(5, .col3 10 13)]
                (.branch 12 [(1, .nontrap4 10 12 13), (4, .nontrap4 11 12 13), (8, .col3 10 12)]
                  (.small)
                  (.cover [.plane 1 2 8 [1, 2, 3, 4, 8]]))
                (.cover [.plane 1 2 5 [1, 2, 3, 4, 5], .plane 7 8 9 [8, 12]]))))
          (.branch 1 []
            (.cover [.plane 0 1 5 [0, 5, 7, 8, 12, 13], .line 1 2 [2, 3, 4]])
            (.branch 2 []
              (.branch 3 [(4, .col3 2 3)]
                (.branch 0 [(7, .nontrap4 0 2 3)]
                  (.branch 8 []
                    (.branch 12 [(5, .nontrap4 0 8 12), (13, .nontrap4 0 8 12)]
                      (.small)
                      (.cover [.plane 0 2 5 [5, 13]]))
                    (.cover [.plane 0 2 5 [5, 13], .single 12]))
                  (.branch 5 []
                    (.branch 13 []
                      (.branch 7 [(8, .nontrap4 5 7 13), (12, .nontrap4 5 7 13)]
                        (.small)
                        (.branch 8 []
                          (.branch 12 []
                            (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (3, 0), v1 := (3, 3, 0), v2 := (1, 1, 0), v3 := (1, 0, 2), b12 := (2, 1, 0), c12 := (2, 3, 0), b13 := (2, 1, 1), c13 := (2, 2, 1), b23 := (1, 0, 1), c23 := (1, 1, 1), u := (0, 1, 0) })
                            (.small))
                          (.small)))
                      (.cover [.plane 2 6 7 [7, 8, 12]]))
                    (.cover [.plane 2 6 7 [7, 8, 12], .single 13])))
                (.branch 4 []
                  (.branch 0 [(7, .nontrap4 0 2 4), (12, .nontrap4 0 4 6)]
                    (.cover [.plane 0 2 5 [5, 13], .single 8])
                    (.branch 13 [(7, .nontrap4 4 9 13), (12, .nontrap4 4 11 13)]
                      (.small)
                      (.cover [.plane 2 6 7 [7, 8, 12], .single 5])))
                  (.cover [.plane 0 1 5 [0, 5, 7, 8, 12, 13]])))
              (.branch 3 []
                (.branch 4 []
                  (.branch 0 [(7, .nontrap4 0 3 4), (12, .nontrap4 0 4 6)]
                    (.cover [.plane 0 5 6 [5, 13], .single 8])
                    (.branch 13 [(7, .nontrap4 4 9 13), (12, .nontrap4 4 11 13)]
                      (.small)
                      (.cover [.plane 7 8 9 [7, 8, 12], .single 5])))
                  (.cover [.plane 0 1 5 [0, 5, 7, 8, 12, 13]]))
                (.cover [.plane 0 1 5 [0, 5, 7, 8, 12, 13], .single 4])))))
        (.cover [.plane 0 1 5 [0, 1, 5, 7, 8, 10, 12, 13], .line 1 2 [2, 3, 4]]))
      (.cover [.plane 0 1 5 [0, 1, 5, 7, 8, 10, 12, 13], .line 1 2 [2, 3, 4], .single 11]))
    (.cover [.plane 0 1 5 [0, 1, 5, 7, 8, 10, 12, 13], .line 1 2 [2, 3, 4], .single 9, .single 11])

def polyCert07 : PolytopeCert :=
  { minX := 0, maxX := 3, minY := 0, maxY := 5, minZ := 0, maxZ := 5
    boxCerts := [{ scale := 5, weights := [3, 2, 0, 1] }, { scale := 5, weights := [0, 1, 3, 2] }, { scale := 1, weights := [0, 1, 0, 0] }, { scale := 1, weights := [1, 0, 1, 1] }, { scale := 1, weights := [1, 0, 0, 0] }, { scale := 1, weights := [0, 1, 1, 1] }]
    vertexFuncs := [(-5, 1, 2), (5, -2, -3), (0, 1, 0), (0, 0, 1)]
    facetTriples := [((0, 0, 0), (1, 0, 0), (2, 5, 0)), ((0, 0, 0), (1, 0, 0), (3, 0, 5)), ((1, 0, 0), (2, 5, 0), (3, 0, 5)), ((0, 0, 0), (2, 5, 0), (3, 0, 5))]
    facetBlockers := [(1, 1, 0), (1, 0, 1), (2, 1, 2), (1, 1, 1)] }

def validSets07 : List (List Nat) := []

def certTree07 : CertTree :=
  .branch 2 []
    (.branch 11 [(6, .col3 2 11)]
      (.branch 0 [(1, .nontrap4 0 2 11)]
        (.branch 8 [(4, .col3 0 8), (10, .nontrap4 0 8 11)]
          (.small)
          (.cover [.plane 2 5 7 [5, 7, 9, 10], .single 3, .single 4]))
        (.cover [.plane 1 2 3 [1, 3, 4, 5], .line 7 9 [7, 9, 10], .single 8]))
      (.branch 0 []
        (.branch 6 [(1, .nontrap4 0 2 6)]
          (.branch 8 [(4, .col3 0 8)]
            (.cover [.plane 2 5 7 [5, 7, 9, 10], .single 3])
            (.cover [.plane 2 5 7 [5, 7, 9, 10], .single 3, .single 4]))
          (.cover [.plane 0 1 3 [1, 3, 5, 10], .plane 0 2 4 [4, 7, 8], .single 9]))
        (.cover [.plane 1 2 3 [1, 3, 4, 5], .plane 6 7 8 [6, 7, 8, 9, 10]])))
    (.branch 5 []
      (.branch 10 []
        (.branch 8 []
          (.branch 11 [(0, .nontrap4 8 10 11), (4, .nontrap4 8 10 11)]
            (.cover [.plane 1 3 7 [1, 3, 7], .single 6, .single 9])
            (.cover [.plane 0 1 3 [0, 1, 3], .plane 6 7 8 [6, 7, 9], .single 4]))
          (.cover [.plane 0 1 3 [0, 1, 3], .line 7 9 [7, 9], .single 4, .single 6, .single 11]))
        (.cover [.plane 0 4 5 [0, 4, 8, 9], .line 1 3 [1, 3], .single 6, .single 7, .single 11]))
      (.branch 7 []
        (.branch 10 [(9, .col3 7 10)]
          (.cover [.plane 0 4 10 [0, 4, 8, 11], .single 1, .single 3, .single 6])
          (.cover [.line 0 4 [0, 4, 8], .single 1, .single 3, .single 6, .single 9, .single 11]))
        (.cover [.plane 0 4 10 [0, 4, 8, 10, 11], .single 1, .single 3, .single 6, .single 9])))

def polyCert08 : PolytopeCert :=
  { minX := 0, maxX := 3, minY := 0, maxY := 3, minZ := 0, maxZ := 3
    boxCerts := [{ scale := 1, weights := [0, 0, 0, 1] }, { scale := 1, weights := [1, 1, 1, 0] }, { scale := 1, weights := [0, 1, 0, 0] }, { scale := 1, weights := [1, 0, 1, 1] }, { scale := 1, weights := [1, 0, 0, 0] }, { scale := 1, weights := [0, 1, 1, 1] }]
    vertexFuncs := [(-1, -1, -1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    facetTriples := [((0, 0, 0), (3, 0, 0), (0, 3, 0)), ((0, 0, 0), (3, 0, 0), (0, 0, 3)), ((3, 0, 0), (0, 3, 0), (0, 0, 3)), ((0, 0, 0), (0, 3, 0), (0, 0, 3))]
    facetBlockers := [(1, 1, 0), (1, 0, 1), (1, 1, 1), (0, 1, 1)] }

def validSets08 : List (List Nat) := [[1, 2, 4, 5, 10, 11, 14, 15, 18], [1, 2, 5, 6, 11, 12, 13, 15, 18], [1, 2, 5, 13, 14, 15, 16, 17, 18], [1, 2, 7, 8, 11, 13, 14, 15, 18], [1, 4, 5, 7, 10, 12, 13, 14, 17], [1, 4, 6, 8, 10, 11, 13, 14, 16], [2, 5, 6, 8, 10, 12, 13, 14, 16], [2, 4, 6, 7, 11, 12, 13, 14, 17], [4, 5, 7, 8, 11, 12, 13, 15, 17], [4, 5, 7, 11, 12, 14, 16, 17, 18], [5, 6, 7, 8, 10, 11, 14, 15, 16], [5, 6, 8, 10, 11, 13, 16, 17, 18]]

def certTree08 : CertTree :=
  .branch 1 []
    (.branch 2 [(0, .col3 1 2), (3, .col3 1 2)]
      (.branch 9 [(4, .nontrap4 1 2 9), (5, .nontrap4 1 2 9), (6, .nontrap4 1 2 9), (7, .nontrap4 1 2 9), (8, .nontrap4 1 2 9)]
        (.cover [.plane 0 1 10 [10, 11, 12, 16, 17, 19], .line 9 15 [15, 18], .single 13, .single 14])
        (.branch 19 [(10, .nontrap4 1 2 19), (11, .nontrap4 1 2 19), (12, .nontrap4 1 2 19), (16, .nontrap4 1 2 19), (17, .nontrap4 1 2 19)]
          (.cover [.plane 0 1 4 [4, 5, 6, 7, 8], .line 9 15 [15, 18], .single 13, .single 14])
          (.branch 5 [(7, .col3 2 5), (8, .col3 1 5)]
            (.branch 15 []
              (.branch 10 [(13, .col3 10 15), (17, .nontrap4 1 2 10)]
                (.branch 4 [(6, .col3 4 5), (16, .nontrap4 4 10 15)]
                  (.branch 11 [(12, .col3 10 11)]
                    (.branch 14 []
                      (.branch 18 []
                        (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 1, 0), v3 := (0, 0, 2), b12 := (1, 0, 0), c12 := (1, 2, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 1, 1), u := (0, 1, 0) })
                        (.small))
                      (.small))
                    (.cover [.plane 1 4 12 [12, 14], .single 18]))
                  (.cover [.plane 0 1 10 [11, 12, 16], .plane 1 6 10 [6, 14, 18]]))
                (.branch 11 [(16, .col3 2 11), (17, .col3 1 11)]
                  (.branch 6 [(4, .col3 5 6)]
                    (.branch 12 [(14, .col3 12 15)]
                      (.branch 13 []
                        (.branch 18 []
                          (.valid { r1 := (1, 0, 1), r2 := (0, 1, 0), w := (0, 0, 1), shift := (-1, 0), v1 := (0, 0, 1), v2 := (1, 0, 2), v3 := (1, 2, 0), b12 := (0, 0, 2), c12 := (1, 0, 1), b13 := (0, 1, 1), c13 := (1, 1, 0), b23 := (0, 1, 2), c23 := (2, 1, 0), u := (1, 0, -1) })
                          (.small))
                        (.small))
                      (.cover [.plane 2 6 11 [14, 18], .single 13]))
                    (.cover [.plane 1 4 11 [4, 13, 18], .plane 2 5 12 [12, 14]]))
                  (.branch 12 [(14, .col3 12 15), (16, .nontrap4 1 2 12)]
                    (.branch 6 [(4, .col3 5 6), (17, .nontrap4 6 12 15)]
                      (.small)
                      (.cover [.plane 1 4 11 [4, 13, 17, 18]]))
                    (.branch 16 []
                      (.branch 17 []
                        (.branch 4 [(6, .col3 4 5), (13, .nontrap4 4 15 16), (18, .nontrap4 4 15 16)]
                          (.small)
                          (.branch 13 []
                            (.branch 6 [(14, .nontrap4 6 15 17), (18, .nontrap4 6 15 17)]
                              (.small)
                              (.branch 14 []
                                (.branch 18 []
                                  (.valid { r1 := (1, 0, 1), r2 := (0, 1, 0), w := (0, 0, 1), shift := (-1, 0), v1 := (0, 0, 1), v2 := (2, 0, 1), v3 := (1, 2, 0), b12 := (0, 0, 2), c12 := (2, 0, 0), b13 := (0, 1, 1), c13 := (1, 1, 0), b23 := (1, 1, 1), c23 := (2, 1, 0), u := (1, 0, -1) })
                                  (.small))
                                (.small)))
                            (.cover [.plane 2 6 11 [6, 14, 18]])))
                        (.cover [.plane 4 5 13 [4, 6, 13, 14, 18]]))
                      (.cover [.plane 4 5 13 [4, 6, 13, 14, 18], .single 17])))))
              (.cover [.plane 0 1 10 [10, 11, 12, 16, 17], .plane 4 5 13 [4, 6, 13, 14, 18]]))
            (.branch 11 [(16, .col3 2 11), (17, .col3 1 11)]
              (.branch 18 []
                (.branch 4 [(8, .nontrap4 1 2 4), (13, .col3 4 18)]
                  (.branch 7 [(6, .nontrap4 1 2 7), (10, .nontrap4 4 7 18)]
                    (.cover [.plane 1 4 12 [12, 14, 15]])
                    (.cover [.plane 0 1 10 [10, 12], .plane 2 6 11 [6, 14], .single 15]))
                  (.branch 6 [(7, .nontrap4 1 2 6), (14, .col3 6 18)]
                    (.branch 12 [(8, .nontrap4 6 12 18), (10, .col3 11 12)]
                      (.small)
                      (.cover [.plane 1 5 10 [8, 10, 13, 15]]))
                    (.branch 7 []
                      (.branch 8 []
                        (.branch 10 [(12, .col3 10 11), (13, .nontrap4 7 10 18), (15, .nontrap4 7 10 18)]
                          (.small)
                          (.branch 13 []
                            (.branch 12 [(14, .nontrap4 8 12 18), (15, .nontrap4 8 12 18)]
                              (.small)
                              (.branch 14 []
                                (.branch 15 []
                                  (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 2, 0), v3 := (0, 0, 2), b12 := (1, 1, 0), c12 := (1, 2, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                                  (.small))
                                (.small)))
                            (.cover [.plane 2 5 12 [12, 14, 15]])))
                        (.cover [.plane 10 11 13 [10, 12, 13, 14, 15]]))
                      (.cover [.plane 10 11 13 [10, 12, 13, 14, 15], .single 8]))))
                (.cover [.plane 0 1 4 [4, 6, 7, 8], .plane 10 11 13 [10, 12, 13, 14, 15]]))
              (.branch 4 [(8, .nontrap4 1 2 4)]
                (.branch 15 []
                  (.branch 6 [(7, .nontrap4 1 2 6)]
                    (.branch 16 [(10, .nontrap4 4 15 16), (12, .nontrap4 1 2 16), (13, .nontrap4 4 15 16), (18, .nontrap4 4 15 16)]
                      (.small)
                      (.cover [.plane 3 6 12 [12, 14, 17, 18], .plane 2 6 10 [10, 13]]))
                    (.cover [.plane 0 4 10 [7, 10, 13, 16, 18], .plane 1 4 12 [12, 14], .single 17]))
                  (.cover [.plane 0 1 10 [10, 12, 16, 17], .plane 0 1 4 [6, 7], .line 4 13 [13, 18], .single 14]))
                (.branch 10 [(17, .nontrap4 1 2 10)]
                  (.branch 18 []
                    (.branch 12 [(16, .nontrap4 1 2 12)]
                      (.branch 7 [(6, .nontrap4 1 2 7), (13, .nontrap4 7 10 18), (15, .nontrap4 7 10 18)]
                        (.small)
                        (.cover [.plane 3 6 12 [6, 8, 14, 15], .single 13]))
                      (.cover [.plane 0 4 10 [7, 13, 15, 16], .plane 1 6 10 [6, 14], .single 8]))
                    (.cover [.plane 0 1 4 [6, 7, 8], .plane 0 1 10 [12, 16], .line 10 13 [13, 15], .single 14]))
                  (.cover [.plane 3 6 12 [6, 8, 12, 14, 15, 17, 18], .line 7 13 [7, 13, 16]])))))))
      (.branch 5 [(8, .col3 1 5)]
        (.branch 6 [(4, .col3 5 6), (7, .nontrap4 1 5 6), (9, .nontrap4 1 5 6)]
          (.branch 13 []
            (.branch 15 [(10, .col3 13 15)]
              (.branch 17 [(3, .nontrap4 6 15 17), (11, .col3 1 17), (12, .nontrap4 6 15 17), (14, .nontrap4 6 15 17), (18, .nontrap4 6 15 17), (19, .nontrap4 6 15 17)]
                (.small)
                (.branch 18 [(0, .nontrap4 13 15 18), (3, .nontrap4 6 15 18), (14, .col3 6 18), (19, .col3 15 18)]
                  (.branch 11 []
                    (.branch 12 [(16, .nontrap4 1 11 12)]
                      (.small)
                      (.small))
                    (.small))
                  (.branch 14 [(12, .col3 14 15), (19, .nontrap4 6 14 15)]
                    (.branch 16 [(0, .nontrap4 13 15 16)]
                      (.branch 11 [(3, .nontrap4 1 11 16)]
                        (.small)
                        (.small))
                      (.cover [.plane 0 1 4 [0, 3], .single 11]))
                    (.cover [.plane 0 1 10 [0, 3, 11, 12, 16, 19]]))))
              (.cover [.plane 0 1 10 [0, 3, 10, 11, 12, 16, 17, 19], .plane 4 5 13 [14, 18]]))
            (.cover [.plane 0 1 10 [0, 3, 10, 11, 12, 16, 17, 19], .line 6 14 [14, 18], .single 15]))
          (.branch 3 [(0, .col3 1 3), (7, .nontrap4 1 3 5), (9, .nontrap4 1 3 5)]
            (.branch 14 []
              (.branch 15 [(12, .col3 14 15), (17, .nontrap4 3 14 15), (18, .nontrap4 3 14 15), (19, .nontrap4 3 14 15)]
                (.branch 16 [(10, .nontrap4 1 3 16), (11, .nontrap4 1 3 16)]
                  (.small)
                  (.cover [.plane 1 5 10 [10, 13], .single 4, .single 11]))
                (.cover [.plane 0 1 10 [10, 11, 12, 16, 17, 19], .plane 4 5 13 [4, 13, 18]]))
              (.cover [.plane 0 1 10 [10, 11, 12, 16, 17, 19], .line 4 13 [4, 13, 18], .single 15]))
            (.branch 12 []
              (.branch 14 [(15, .col3 12 14)]
                (.branch 16 [(0, .nontrap4 1 12 16), (10, .nontrap4 1 12 16), (11, .nontrap4 1 12 16), (17, .nontrap4 1 12 16), (19, .nontrap4 1 12 16)]
                  (.cover [.plane 0 4 10 [4, 7, 9, 13, 18]])
                  (.branch 17 [(0, .nontrap4 1 12 17), (9, .nontrap4 12 14 17), (11, .col3 1 17), (19, .col3 12 17)]
                    (.branch 7 []
                      (.branch 10 []
                        (.branch 18 [(4, .nontrap4 7 10 18), (13, .nontrap4 7 10 18)]
                          (.small)
                          (.branch 4 []
                            (.branch 13 []
                              (.valid { r1 := (0, 1, 0), r2 := (1, 0, 0), w := (0, 0, -1), shift := (0, 0), v1 := (0, 0, 1), v2 := (0, 2, 0), v3 := (2, 0, 1), b12 := (0, 1, 0), c12 := (0, 1, 1), b13 := (1, 0, 0), c13 := (1, 0, 2), b23 := (1, 1, 0), c23 := (1, 1, 1), u := (0, 0, 1) })
                              (.small))
                            (.small)))
                        (.cover [.plane 1 4 11 [4, 13, 18]]))
                      (.cover [.plane 1 4 11 [4, 13, 18], .single 10]))
                    (.branch 11 [(10, .col3 11 12), (19, .nontrap4 1 11 12)]
                      (.branch 18 [(9, .nontrap4 12 14 18)]
                        (.branch 13 [(4, .col3 13 18)]
                          (.branch 7 [(0, .nontrap4 7 13 18)]
                            (.small)
                            (.small))
                          (.cover [.plane 0 1 4 [0, 4, 7]]))
                        (.cover [.plane 0 1 4 [0, 4, 7, 9], .single 13]))
                      (.cover [.plane 0 4 10 [0, 4, 7, 9, 10, 13, 18, 19]]))))
                (.cover [.plane 0 4 10 [0, 4, 7, 9, 10, 13, 15, 16, 18, 19], .line 1 11 [11, 17]]))
              (.cover [.plane 0 4 10 [0, 4, 7, 9, 10, 13, 15, 16, 18, 19], .plane 1 5 11 [11, 14, 17]]))))
        (.branch 11 [(17, .col3 1 11)]
          (.branch 12 [(10, .col3 11 12), (16, .nontrap4 1 11 12), (19, .nontrap4 1 11 12)]
            (.branch 13 []
              (.branch 18 [(4, .col3 13 18)]
                (.branch 0 [(3, .col3 0 1), (7, .nontrap4 0 13 18), (9, .nontrap4 0 13 18), (15, .nontrap4 0 13 18)]
                  (.cover [.plane 3 6 12 [6, 8, 14]])
                  (.cover [.plane 3 6 12 [3, 6, 8, 9, 14, 15], .single 7]))
                (.cover [.plane 0 1 4 [0, 3, 4, 6, 7, 8, 9], .plane 10 11 13 [14, 15]]))
              (.cover [.plane 0 1 4 [0, 3, 4, 6, 7, 8, 9], .line 12 14 [14, 15], .single 18]))
            (.branch 14 []
              (.branch 3 [(0, .col3 1 3), (16, .nontrap4 1 3 11), (19, .nontrap4 1 3 11)]
                (.branch 18 [(6, .col3 14 18), (8, .nontrap4 3 14 18), (9, .nontrap4 3 14 18), (15, .nontrap4 3 14 18)]
                  (.cover [.plane 0 4 10 [4, 7, 10, 13]])
                  (.cover [.plane 0 1 4 [4, 6, 7, 8, 9], .plane 10 11 13 [10, 13, 15]]))
                (.branch 6 [(18, .col3 6 14)]
                  (.branch 8 [(0, .nontrap4 1 6 8), (7, .nontrap4 1 6 8), (9, .col3 6 8), (19, .nontrap4 6 8 14)]
                    (.branch 4 []
                      (.branch 16 []
                        (.branch 15 [(10, .nontrap4 4 15 16), (13, .nontrap4 4 15 16)]
                          (.small)
                          (.branch 10 []
                            (.branch 13 []
                              (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 0, 0), v2 := (0, 1, 0), v3 := (0, 1, 2), b12 := (1, 0, 0), c12 := (1, 1, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                              (.small))
                            (.small)))
                        (.cover [.plane 1 5 10 [10, 13, 15]]))
                      (.cover [.plane 1 5 10 [10, 13, 15], .single 16]))
                    (.cover [.plane 0 4 10 [0, 4, 7, 9, 10, 13, 15, 16, 19]]))
                  (.cover [.plane 0 4 10 [0, 4, 7, 9, 10, 13, 15, 16, 18, 19], .single 8])))
              (.cover [.plane 0 4 10 [0, 4, 7, 9, 10, 13, 15, 16, 18, 19], .line 3 6 [3, 6, 8]])))
          (.branch 0 [(3, .col3 0 1)]
            (.branch 6 [(7, .nontrap4 0 1 6), (8, .nontrap4 0 1 6), (9, .nontrap4 0 1 6)]
              (.branch 12 [(16, .nontrap4 0 1 12), (17, .nontrap4 0 1 12), (19, .nontrap4 0 1 12)]
                (.cover [.plane 0 4 10 [4, 10, 13, 15, 18], .single 14])
                (.cover [.plane 0 4 10 [4, 10, 13, 15, 16, 18, 19], .single 14, .single 17]))
              (.cover [.plane 0 4 10 [4, 7, 9, 10, 13, 15, 16, 18, 19], .line 8 14 [8, 14, 17], .single 12]))
            (.branch 4 []
              (.branch 10 []
                (.branch 7 [(3, .nontrap4 1 4 7), (6, .nontrap4 1 4 7), (9, .col3 4 7), (18, .nontrap4 4 7 10), (19, .nontrap4 4 7 10)]
                  (.cover [.plane 0 4 10 [13, 15, 16], .plane 4 8 10 [8, 14, 17], .single 12])
                  (.branch 16 [(3, .nontrap4 1 10 16), (9, .nontrap4 4 10 16), (12, .nontrap4 1 10 16), (15, .nontrap4 4 10 16), (19, .col3 10 16)]
                    (.cover [.plane 0 4 10 [13, 18], .plane 4 8 10 [8, 14, 17], .single 6])
                    (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .single 13])))
                (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 7 13 [7, 13, 16]]))
              (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 7 13 [7, 13, 16], .single 10]))))))
    (.branch 2 []
      (.branch 5 [(7, .col3 2 5)]
        (.branch 4 [(6, .col3 4 5), (8, .nontrap4 2 4 5), (9, .nontrap4 2 4 5)]
          (.branch 14 []
            (.branch 15 [(12, .col3 14 15)]
              (.branch 16 [(0, .nontrap4 4 15 16), (10, .nontrap4 4 15 16), (11, .col3 2 16), (13, .nontrap4 4 15 16), (18, .nontrap4 4 15 16), (19, .nontrap4 4 15 16)]
                (.small)
                (.branch 18 [(0, .nontrap4 4 15 18), (3, .nontrap4 14 15 18), (13, .col3 4 18), (19, .col3 15 18)]
                  (.branch 10 []
                    (.branch 11 [(17, .nontrap4 2 10 11)]
                      (.small)
                      (.small))
                    (.small))
                  (.branch 13 [(10, .col3 13 15), (19, .nontrap4 4 13 15)]
                    (.branch 17 [(3, .nontrap4 14 15 17)]
                      (.branch 11 [(0, .nontrap4 2 11 17)]
                        (.small)
                        (.small))
                      (.cover [.plane 0 1 4 [0, 3], .single 11]))
                    (.cover [.plane 0 1 10 [0, 3, 10, 11, 17, 19]]))))
              (.cover [.plane 0 1 10 [0, 3, 10, 11, 12, 16, 17, 19], .plane 4 5 13 [13, 18]]))
            (.cover [.plane 0 1 10 [0, 3, 10, 11, 12, 16, 17, 19], .line 4 13 [13, 18], .single 15]))
          (.branch 0 [(3, .col3 0 2), (8, .nontrap4 0 2 5), (9, .nontrap4 0 2 5)]
            (.branch 13 []
              (.branch 15 [(10, .col3 13 15), (16, .nontrap4 0 13 15), (18, .nontrap4 0 13 15), (19, .nontrap4 0 13 15)]
                (.branch 17 [(11, .nontrap4 0 2 17), (12, .nontrap4 0 2 17)]
                  (.small)
                  (.cover [.plane 2 5 12 [12, 14], .single 6, .single 11]))
                (.cover [.plane 0 1 10 [10, 11, 12, 16, 17, 19], .plane 4 5 13 [6, 14, 18]]))
              (.cover [.plane 0 1 10 [10, 11, 12, 16, 17, 19], .line 6 14 [6, 14, 18], .single 15]))
            (.branch 10 []
              (.branch 13 [(15, .col3 10 13)]
                (.branch 16 [(3, .nontrap4 2 10 16), (9, .nontrap4 10 13 16), (11, .col3 2 16), (17, .nontrap4 2 10 16), (19, .col3 10 16)]
                  (.branch 8 []
                    (.branch 12 []
                      (.branch 18 [(6, .nontrap4 8 12 18), (14, .nontrap4 8 12 18)]
                        (.small)
                        (.branch 6 []
                          (.branch 14 []
                            (.valid { r1 := (0, 1, 0), r2 := (1, 0, 0), w := (0, 0, -1), shift := (0, 0), v1 := (0, 0, 2), v2 := (0, 2, 1), v3 := (2, 0, 0), b12 := (0, 1, 1), c12 := (0, 1, 2), b13 := (1, 0, 0), c13 := (1, 0, 2), b23 := (1, 1, 0), c23 := (1, 1, 1), u := (0, 0, 1) })
                            (.small))
                          (.small)))
                      (.cover [.plane 2 6 11 [6, 14, 18]]))
                    (.cover [.plane 2 6 11 [6, 14, 18], .single 12]))
                  (.branch 11 [(12, .col3 10 11), (17, .nontrap4 2 10 11), (19, .nontrap4 2 10 11)]
                    (.branch 18 [(9, .nontrap4 10 13 18)]
                      (.branch 14 [(6, .col3 14 18)]
                        (.branch 8 [(3, .nontrap4 8 14 18)]
                          (.small)
                          (.small))
                        (.cover [.plane 0 1 4 [3, 6, 8]]))
                      (.cover [.plane 0 1 4 [3, 6, 8, 9], .single 14]))
                    (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 17, 18, 19]])))
                (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 2 11 [11, 16]]))
              (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .plane 2 5 11 [11, 13, 16]]))))
        (.branch 11 [(16, .col3 2 11)]
          (.branch 10 [(12, .col3 10 11), (17, .nontrap4 2 10 11), (19, .nontrap4 2 10 11)]
            (.branch 14 []
              (.branch 18 [(6, .col3 14 18)]
                (.branch 3 [(0, .col3 2 3), (8, .nontrap4 3 14 18), (9, .nontrap4 3 14 18), (15, .nontrap4 3 14 18)]
                  (.cover [.plane 0 4 10 [4, 7, 13]])
                  (.cover [.plane 0 4 10 [0, 4, 7, 9, 13, 15], .single 8]))
                (.cover [.plane 0 1 4 [0, 3, 4, 6, 7, 8, 9], .plane 10 11 13 [13, 15]]))
              (.cover [.plane 0 1 4 [0, 3, 4, 6, 7, 8, 9], .line 10 13 [13, 15], .single 18]))
            (.branch 13 []
              (.branch 0 [(3, .col3 0 2), (17, .nontrap4 0 2 11), (19, .nontrap4 0 2 11)]
                (.branch 18 [(4, .col3 13 18), (7, .nontrap4 0 13 18), (9, .nontrap4 0 13 18), (15, .nontrap4 0 13 18)]
                  (.cover [.plane 2 6 11 [6, 14], .single 8, .single 12])
                  (.cover [.plane 0 1 4 [4, 6, 7, 8, 9], .plane 10 11 13 [12, 14, 15]]))
                (.branch 4 [(18, .col3 4 13)]
                  (.branch 7 [(3, .nontrap4 2 4 7), (8, .nontrap4 2 4 7), (9, .col3 4 7), (19, .nontrap4 4 7 13)]
                    (.branch 6 []
                      (.branch 17 []
                        (.branch 15 [(12, .nontrap4 6 15 17), (14, .nontrap4 6 15 17)]
                          (.small)
                          (.branch 12 []
                            (.branch 14 []
                              (.valid { r1 := (0, 1, 0), r2 := (1, 0, 0), w := (0, 0, -1), shift := (0, 0), v1 := (0, 0, 2), v2 := (0, 2, 0), v3 := (2, 0, 1), b12 := (0, 1, 0), c12 := (0, 1, 2), b13 := (1, 0, 1), c13 := (1, 0, 2), b23 := (1, 1, 0), c23 := (1, 1, 1), u := (0, 0, 1) })
                              (.small))
                            (.small)))
                        (.cover [.plane 2 5 12 [12, 14, 15]]))
                      (.cover [.plane 2 5 12 [12, 14, 15], .single 17]))
                    (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 19]]))
                  (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .single 7])))
              (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 0 4 [0, 4, 7]])))
          (.branch 0 [(3, .col3 0 2)]
            (.branch 6 [(8, .nontrap4 0 2 6)]
              (.branch 17 [(10, .nontrap4 0 2 17), (12, .nontrap4 0 2 17), (19, .nontrap4 0 2 17)]
                (.cover [.plane 0 4 10 [4, 7, 9, 13, 15, 16, 18], .single 14])
                (.cover [.plane 0 4 10 [4, 7, 9, 10, 13, 15, 16, 18, 19], .single 12, .single 14]))
              (.cover [.plane 0 4 10 [4, 7, 9, 10, 13, 15, 16, 18, 19], .line 8 14 [8, 14, 17], .single 12]))
            (.branch 4 []
              (.branch 10 []
                (.branch 3 [(7, .nontrap4 2 3 4), (8, .nontrap4 2 3 4), (9, .nontrap4 2 3 4), (16, .nontrap4 2 3 10), (17, .nontrap4 2 3 10), (19, .nontrap4 2 3 10)]
                  (.cover [.plane 3 6 12 [6, 12, 14, 15, 18], .single 13])
                  (.branch 6 [(8, .nontrap4 2 4 6)]
                    (.branch 17 [(12, .nontrap4 2 10 17), (16, .nontrap4 2 10 17), (19, .nontrap4 2 10 17)]
                      (.cover [.plane 0 4 10 [7, 9, 13, 15, 18], .single 14])
                      (.cover [.plane 0 4 10 [7, 9, 13, 15, 16, 18, 19], .single 12, .single 14]))
                    (.cover [.plane 0 4 10 [7, 9, 13, 15, 16, 18, 19], .plane 4 8 10 [8, 14, 17], .single 12])))
                (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 7 13 [7, 13, 16]]))
              (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 7 13 [7, 13, 16], .single 10])))))
      (.branch 4 []
        (.branch 7 [(0, .col3 4 7), (9, .col3 4 7)]
          (.branch 19 [(10, .nontrap4 4 7 19), (13, .nontrap4 4 7 19), (15, .nontrap4 4 7 19), (16, .nontrap4 4 7 19), (18, .nontrap4 4 7 19)]
            (.cover [.plane 3 6 12 [3, 6, 8, 12, 14, 17], .single 5, .single 11])
            (.branch 3 [(5, .nontrap4 3 4 7), (6, .nontrap4 3 4 7), (8, .nontrap4 3 4 7)]
              (.cover [.plane 0 4 10 [10, 13, 15, 16, 18], .line 3 12 [12, 17], .single 11, .single 14])
              (.branch 13 [(16, .col3 7 13), (18, .col3 4 13)]
                (.branch 15 [(10, .col3 13 15)]
                  (.branch 5 [(6, .col3 4 5)]
                    (.branch 12 [(14, .col3 12 15)]
                      (.branch 8 []
                        (.branch 11 []
                          (.branch 17 []
                            (.valid { r1 := (0, 0, 1), r2 := (1, 1, 0), w := (0, 1, 0), shift := (0, -1), v1 := (0, 1, 0), v2 := (1, 0, 2), v3 := (1, 2, 0), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (0, 2, 0), c13 := (1, 1, 0), b23 := (0, 2, 1), c23 := (2, 0, 1), u := (1, -1, 0) })
                            (.small))
                          (.small))
                        (.small))
                      (.cover [.plane 1 5 11 [8, 11, 14, 17]]))
                    (.cover [.plane 3 6 12 [6, 8, 12, 14, 17], .single 11]))
                  (.cover [.plane 4 5 10 [5, 6, 10, 11, 12], .plane 7 8 13 [8, 14, 17]]))
                (.branch 5 [(6, .col3 4 5)]
                  (.branch 11 []
                    (.branch 12 [(10, .col3 11 12)]
                      (.branch 16 [(15, .nontrap4 4 7 16)]
                        (.branch 18 []
                          (.branch 8 [(14, .nontrap4 8 12 18), (17, .nontrap4 8 12 18)]
                            (.small)
                            (.branch 14 []
                              (.branch 17 []
                                (.valid { r1 := (0, 0, 1), r2 := (1, 1, 0), w := (0, 1, 0), shift := (0, -1), v1 := (0, 1, 0), v2 := (1, 0, 2), v3 := (2, 1, 0), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (0, 2, 0), c13 := (2, 0, 0), b23 := (1, 1, 1), c23 := (2, 0, 1), u := (1, -1, 0) })
                                (.small))
                              (.small)))
                          (.cover [.plane 1 5 11 [8, 14, 17]]))
                        (.cover [.plane 3 6 12 [8, 14, 15, 17, 18]]))
                      (.cover [.plane 0 4 10 [10, 15, 16, 18], .plane 1 5 11 [8, 14, 17]]))
                    (.cover [.plane 0 4 10 [10, 15, 16, 18], .line 8 14 [8, 14, 17], .single 12]))
                  (.branch 10 [(18, .nontrap4 4 7 10)]
                    (.branch 11 [(12, .col3 10 11)]
                      (.cover [.plane 0 4 10 [15, 16], .plane 4 8 10 [8, 14, 17], .single 6])
                      (.cover [.plane 3 6 12 [6, 8, 12, 14, 15, 17], .single 16]))
                    (.cover [.plane 3 6 12 [6, 8, 12, 14, 15, 17, 18], .single 11, .single 16]))))))
          (.branch 5 [(6, .col3 4 5)]
            (.branch 3 [(8, .nontrap4 3 4 5), (9, .nontrap4 3 4 5)]
              (.branch 11 []
                (.branch 14 []
                  (.branch 15 [(12, .col3 14 15), (17, .nontrap4 3 14 15), (18, .nontrap4 3 14 15), (19, .nontrap4 3 14 15)]
                    (.cover [.plane 0 4 10 [0, 10, 13, 16]])
                    (.cover [.plane 0 1 10 [0, 10, 12, 16, 17, 19], .plane 4 5 13 [13, 18]]))
                  (.cover [.plane 0 1 10 [0, 10, 12, 16, 17, 19], .line 4 13 [13, 18], .single 15]))
                (.cover [.plane 0 4 10 [0, 10, 13, 15, 16, 18, 19], .line 3 12 [12, 17], .single 14]))
              (.branch 11 []
                (.branch 12 [(10, .col3 11 12)]
                  (.branch 0 [(9, .col3 0 4), (16, .nontrap4 0 11 12), (17, .nontrap4 0 11 12), (19, .nontrap4 0 11 12)]
                    (.branch 15 [(14, .col3 12 15), (18, .nontrap4 0 4 15)]
                      (.small)
                      (.cover [.plane 4 5 13 [13, 14, 18], .single 8]))
                    (.branch 13 [(18, .col3 4 13)]
                      (.branch 16 [(9, .nontrap4 4 13 16), (15, .nontrap4 4 13 16)]
                        (.branch 19 [(17, .col3 12 19)]
                          (.branch 8 [(14, .nontrap4 8 12 19)]
                            (.small)
                            (.small))
                          (.cover [.plane 1 5 11 [8, 14, 17]]))
                        (.cover [.plane 3 6 12 [8, 9, 14, 15, 17, 19]]))
                      (.cover [.plane 3 6 12 [8, 9, 14, 15, 17, 18, 19], .single 16])))
                  (.cover [.plane 0 4 10 [0, 9, 10, 13, 15, 16, 18, 19], .plane 1 5 11 [8, 14, 17]]))
                (.cover [.plane 0 4 10 [0, 9, 10, 13, 15, 16, 18, 19], .line 8 14 [8, 14, 17], .single 12])))
            (.branch 13 [(18, .col3 4 13)]
              (.branch 11 []
                (.branch 15 [(10, .col3 13 15), (16, .nontrap4 4 13 15), (19, .nontrap4 4 13 15)]
                  (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 17], .single 0])
                  (.branch 14 []
                    (.branch 9 [(0, .col3 4 9), (16, .nontrap4 4 9 13), (19, .nontrap4 4 9 13)]
                      (.cover [.plane 3 6 12 [3, 6, 8, 12, 17], .single 10])
                      (.branch 8 [(17, .col3 8 14)]
                        (.branch 6 [(0, .nontrap4 4 6 8), (3, .col3 6 8), (19, .nontrap4 6 8 14)]
                          (.cover [.plane 4 5 10 [10, 12], .single 16])
                          (.cover [.plane 0 1 10 [0, 3, 10, 12, 16, 19]]))
                        (.cover [.plane 0 1 10 [0, 3, 10, 12, 16, 17, 19], .single 6])))
                    (.cover [.plane 0 1 10 [0, 3, 10, 12, 16, 17, 19], .plane 3 6 11 [6, 8, 9]])))
                (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 19], .plane 0 4 10 [0, 10, 16]]))
              (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 0 10 [0, 10, 16], .single 11]))))
        (.branch 5 []
          (.branch 6 []
            (.branch 8 [(0, .nontrap4 5 6 8), (3, .col3 6 8), (9, .col3 6 8)]
              (.branch 10 []
                (.branch 11 [(12, .col3 10 11)]
                  (.branch 19 [(14, .nontrap4 6 8 19), (15, .nontrap4 6 8 19), (16, .col3 10 19), (17, .nontrap4 6 8 19), (18, .nontrap4 6 8 19)]
                    (.small)
                    (.branch 14 [(17, .col3 8 14), (18, .col3 6 14)]
                      (.branch 15 [(13, .col3 10 15)]
                        (.branch 7 []
                          (.branch 16 []
                            (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 0, 0), v2 := (0, 2, 0), v3 := (0, 1, 2), b12 := (1, 0, 0), c12 := (1, 2, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 1, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                            (.small))
                          (.small))
                        (.cover [.plane 2 5 11 [7, 13, 16]]))
                      (.branch 17 [(15, .nontrap4 6 8 17)]
                        (.branch 18 []
                          (.branch 7 [(13, .nontrap4 7 10 18), (16, .nontrap4 7 10 18)]
                            (.small)
                            (.branch 13 []
                              (.branch 16 []
                                (.valid { r1 := (1, 0, 1), r2 := (0, 1, 0), w := (0, 0, 1), shift := (-1, 0), v1 := (1, 0, 0), v2 := (2, 0, 1), v3 := (0, 2, 1), b12 := (1, 0, 1), c12 := (2, 0, 0), b13 := (0, 1, 1), c13 := (1, 1, 0), b23 := (0, 1, 2), c23 := (2, 1, 0), u := (1, 0, -1) })
                                (.small))
                              (.small)))
                          (.cover [.plane 2 5 11 [7, 13, 16]]))
                        (.cover [.plane 0 4 10 [7, 13, 15, 16, 18]]))))
                  (.cover [.plane 3 6 12 [12, 14, 15, 17, 18, 19], .line 7 13 [7, 13, 16]]))
                (.cover [.plane 3 6 12 [12, 14, 15, 17, 18, 19], .plane 2 5 11 [7, 11, 13, 16]]))
              (.branch 0 [(7, .nontrap4 0 5 6), (9, .nontrap4 0 5 6)]
                (.branch 11 []
                  (.branch 13 []
                    (.branch 15 [(10, .col3 13 15), (16, .nontrap4 0 13 15), (18, .nontrap4 0 13 15), (19, .nontrap4 0 13 15)]
                      (.cover [.plane 3 6 12 [3, 12, 14, 17]])
                      (.cover [.plane 0 1 10 [3, 10, 12, 16, 17, 19], .plane 4 5 13 [14, 18]]))
                    (.cover [.plane 0 1 10 [3, 10, 12, 16, 17, 19], .line 6 14 [14, 18], .single 15]))
                  (.cover [.plane 3 6 12 [3, 12, 14, 15, 17, 18, 19], .line 0 10 [10, 16], .single 13]))
                (.branch 10 []
                  (.branch 11 [(12, .col3 10 11)]
                    (.branch 3 [(9, .col3 3 6), (16, .nontrap4 3 10 11), (17, .nontrap4 3 10 11), (19, .nontrap4 3 10 11)]
                      (.branch 15 [(13, .col3 10 15), (18, .nontrap4 3 6 15)]
                        (.small)
                        (.cover [.plane 4 5 13 [13, 14, 18], .single 7]))
                      (.branch 14 [(18, .col3 6 14)]
                        (.branch 17 [(9, .nontrap4 6 14 17), (15, .nontrap4 6 14 17)]
                          (.branch 19 [(16, .col3 10 19)]
                            (.branch 7 [(13, .nontrap4 7 10 19)]
                              (.small)
                              (.small))
                            (.cover [.plane 2 5 11 [7, 13, 16]]))
                          (.cover [.plane 0 4 10 [7, 9, 13, 15, 16, 19]]))
                        (.cover [.plane 0 4 10 [7, 9, 13, 15, 16, 18, 19], .single 17])))
                    (.cover [.plane 3 6 12 [3, 9, 12, 14, 15, 17, 18, 19], .line 7 13 [7, 13, 16]]))
                  (.cover [.plane 3 6 12 [3, 9, 12, 14, 15, 17, 18, 19], .plane 2 5 11 [7, 11, 13, 16]]))))
            (.branch 7 []
              (.branch 0 [(3, .nontrap4 0 5 7), (9, .col3 0 7)]
                (.branch 11 []
                  (.branch 12 [(10, .col3 11 12), (16, .nontrap4 0 11 12), (17, .nontrap4 0 11 12), (19, .nontrap4 0 11 12)]
                    (.branch 18 [(13, .nontrap4 0 7 18), (15, .nontrap4 0 7 18)]
                      (.small)
                      (.cover [.plane 2 5 12 [14, 15], .single 8, .single 13]))
                    (.cover [.plane 0 4 10 [10, 13, 15, 16, 18, 19], .plane 1 5 11 [8, 14, 17]]))
                  (.cover [.plane 0 4 10 [10, 13, 15, 16, 18, 19], .line 8 14 [8, 14, 17], .single 12]))
                (.branch 10 []
                  (.branch 11 [(12, .col3 10 11)]
                    (.branch 3 [(16, .nontrap4 3 10 11), (17, .nontrap4 3 10 11), (19, .nontrap4 3 10 11)]
                      (.branch 18 [(9, .nontrap4 7 10 18), (13, .nontrap4 7 10 18), (15, .nontrap4 7 10 18)]
                        (.small)
                        (.cover [.plane 0 1 4 [8, 9], .plane 10 11 13 [13, 14, 15]]))
                      (.cover [.plane 0 4 10 [9, 13, 15, 16, 18, 19], .plane 1 5 11 [8, 14, 17]]))
                    (.cover [.plane 3 6 12 [3, 8, 9, 12, 14, 15, 17, 18, 19], .line 7 13 [13, 16]]))
                  (.cover [.plane 3 6 12 [3, 8, 9, 12, 14, 15, 17, 18, 19], .plane 2 5 11 [11, 13, 16]])))
              (.branch 11 []
                (.branch 13 []
                  (.branch 10 [(12, .col3 10 11), (15, .col3 10 13)]
                    (.branch 3 [(16, .nontrap4 3 10 11), (17, .nontrap4 3 10 11), (19, .nontrap4 3 10 11)]
                      (.branch 8 [(0, .nontrap4 3 5 8), (9, .col3 3 8)]
                        (.small)
                        (.cover [.plane 0 4 10 [0, 9, 18], .single 14]))
                      (.cover [.plane 0 4 10 [0, 9, 16, 18, 19], .plane 1 5 11 [8, 14, 17]]))
                    (.branch 16 []
                      (.branch 0 [(3, .nontrap4 0 11 16), (9, .nontrap4 0 13 16), (12, .nontrap4 0 11 16), (15, .nontrap4 0 13 16), (19, .col3 0 16)]
                        (.cover [.plane 1 5 11 [8, 14, 17], .single 18])
                        (.cover [.plane 3 6 12 [3, 8, 9, 12, 14, 15, 17, 18, 19]]))
                      (.cover [.plane 3 6 12 [3, 8, 9, 12, 14, 15, 17, 18, 19], .single 0])))
                  (.cover [.plane 3 6 12 [3, 8, 9, 12, 14, 15, 17, 18, 19], .line 0 10 [0, 10, 16]]))
                (.cover [.plane 3 6 12 [3, 8, 9, 12, 14, 15, 17, 18, 19], .line 0 10 [0, 10, 16], .single 13]))))
          (.branch 7 []
            (.branch 13 [(16, .col3 7 13)]
              (.branch 10 [(15, .col3 10 13), (18, .nontrap4 7 10 13), (19, .nontrap4 7 10 13)]
                (.branch 11 [(12, .col3 10 11)]
                  (.branch 17 [(3, .nontrap4 10 11 17)]
                    (.branch 8 [(14, .col3 8 17)]
                      (.cover [.plane 0 1 4 [0, 6, 9]])
                      (.cover [.plane 0 4 10 [0, 9], .single 6, .single 14]))
                    (.cover [.plane 0 1 4 [0, 3, 6, 8, 9], .single 14]))
                  (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 17], .single 0]))
                (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .single 0, .single 11]))
              (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 0 10 [0, 10, 16], .single 11]))
            (.cover [.plane 3 6 12 [3, 6, 8, 9, 12, 14, 15, 17, 18, 19], .line 0 10 [0, 10, 16], .single 11, .single 13])))))

def polyCert09 : PolytopeCert :=
  { minX := 0, maxX := 3, minY := 0, maxY := 3, minZ := 0, maxZ := 3
    boxCerts := [{ scale := 3, weights := [2, 0, 1, 1] }, { scale := 3, weights := [1, 1, 2, 0] }, { scale := 1, weights := [0, 0, 1, 0] }, { scale := 3, weights := [3, 1, 0, 1] }, { scale := 1, weights := [1, 0, 0, 0] }, { scale := 3, weights := [0, 1, 3, 1] }]
    vertexFuncs := [(-3, 0, 1), (3, 1, 0), (0, 3, 2), (0, 2, 3)]
    facetTriples := [((0, 0, 0), (3, 0, 0), (1, 3, 0)), ((3, 0, 0), (1, 3, 0), (2, 0, 3)), ((0, 0, 0), (3, 0, 0), (2, 0, 3)), ((0, 0, 0), (1, 3, 0), (2, 0, 3))]
    facetBlockers := [(1, 1, 0), (2, 1, 1), (1, 0, 1), (1, 1, 1)] }

def validSets09 : List (List Nat) := []

def certTree09 : CertTree :=
  .branch 4 []
    (.branch 12 []
      (.branch 2 []
        (.branch 11 []
          (.branch 5 [(13, .col3 5 11)]
            (.branch 0 [(1, .nontrap4 0 5 11), (3, .nontrap4 0 5 11), (6, .nontrap4 0 5 11), (7, .nontrap4 0 5 11), (9, .col3 0 2)]
              (.small)
              (.branch 7 []
                (.branch 8 [(9, .col3 7 8), (10, .col3 7 8)]
                  (.cover [.plane 0 1 3 [1, 3, 6]])
                  (.cover [.plane 0 1 3 [1, 3, 6], .plane 7 8 11 [9, 10]]))
                (.cover [.plane 1 2 3 [1, 3, 6], .plane 7 8 11 [8, 9, 10]])))
            (.branch 3 []
              (.branch 6 [(0, .nontrap4 3 6 11), (1, .col3 3 6), (13, .nontrap4 3 6 11)]
                (.cover [.plane 3 4 7 [7, 8, 9, 10]])
                (.cover [.plane 0 1 2 [0, 1, 7, 8, 9, 10, 13]]))
              (.cover [.plane 0 1 2 [0, 1, 7, 8, 9, 10, 13], .single 6])))
          (.cover [.plane 0 1 2 [0, 1, 7, 8, 9, 10, 13], .plane 1 2 3 [3, 5, 6]]))
        (.cover [.plane 0 1 3 [0, 1, 3, 5, 6, 7, 11, 13], .line 7 8 [8, 9, 10]]))
      (.cover [.plane 0 1 2 [0, 1, 2, 7, 8, 9, 10, 13], .line 1 3 [3, 5, 6], .single 11]))
    (.cover [.plane 0 1 2 [0, 1, 2, 7, 8, 9, 10, 13], .line 1 3 [3, 5, 6], .single 11, .single 12])

def polyCert10 : PolytopeCert :=
  { minX := 0, maxX := 4, minY := 0, maxY := 4, minZ := 0, maxZ := 2
    boxCerts := [{ scale := 1, weights := [1, 0, 0, 0] }, { scale := 1, weights := [0, 1, 2, 1] }, { scale := 1, weights := [0, 1, 0, 0] }, { scale := 1, weights := [1, 0, 2, 1] }, { scale := 1, weights := [0, 0, 1, 0] }, { scale := 2, weights := [1, 1, 0, 1] }]
    vertexFuncs := [(-1, -1, -1), (1, 0, 1), (0, 1, 1), (0, 0, 2)]
    facetTriples := [((0, 0, 0), (0, 4, 0), (0, 0, 2)), ((0, 0, 0), (4, 0, 0), (0, 0, 2)), ((0, 0, 0), (4, 0, 0), (0, 4, 0)), ((4, 0, 0), (0, 4, 0), (0, 0, 2))]
    facetBlockers := [(0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1)] }

def validSets10 : List (List Nat) := [[1, 2, 4, 11, 12, 13, 15, 16, 17], [1, 2, 3, 4, 12, 13, 15, 16, 20], [1, 2, 3, 4, 9, 10, 12, 13, 17], [1, 2, 5, 6, 10, 11, 12, 13, 17], [1, 2, 5, 6, 9, 10, 12, 14, 17], [2, 4, 6, 7, 10, 11, 12, 14, 17], [2, 4, 6, 10, 11, 13, 16, 17, 18], [2, 4, 6, 7, 10, 11, 16, 18, 19], [2, 4, 10, 11, 12, 13, 16, 19, 20]]

def certTree10 : CertTree :=
  .branch 2 []
    (.branch 1 [(0, .col3 1 2)]
      (.branch 7 [(3, .nontrap4 1 2 7), (4, .nontrap4 1 2 7), (5, .nontrap4 1 2 7), (6, .nontrap4 1 2 7), (8, .nontrap4 1 2 7)]
        (.cover [.plane 0 3 9 [9, 11, 13, 14, 15, 17, 18, 19, 20, 21], .line 1 10 [10, 16], .single 12])
        (.branch 19 [(9, .nontrap4 1 2 19), (10, .nontrap4 1 2 19), (15, .nontrap4 1 2 19), (16, .nontrap4 1 2 19), (21, .nontrap4 1 2 19)]
          (.cover [.plane 0 3 9 [3, 5, 8, 11, 13, 14, 17, 18, 20], .line 1 4 [4, 6], .single 12])
          (.branch 4 [(5, .col3 2 4), (6, .col3 1 4), (8, .nontrap4 1 2 4)]
            (.branch 12 [(18, .col3 2 12)]
              (.branch 16 [(9, .nontrap4 1 2 16), (10, .col3 1 16), (14, .nontrap4 2 12 16), (21, .col3 2 16)]
                (.branch 13 []
                  (.branch 15 []
                    (.branch 11 [(3, .nontrap4 11 13 15), (20, .nontrap4 11 13 15)]
                      (.branch 17 []
                        (.valid { r1 := (1, 0, 1), r2 := (0, 1, 0), w := (0, 0, 1), shift := (-1, 0), v1 := (0, 0, 1), v2 := (2, 0, 1), v3 := (1, 2, 0), b12 := (0, 0, 2), c12 := (2, 0, 0), b13 := (0, 1, 1), c13 := (1, 1, 0), b23 := (1, 1, 1), c23 := (2, 1, 0), u := (1, 0, -1) })
                        (.small))
                      (.branch 17 [(3, .nontrap4 13 15 17), (20, .nontrap4 13 15 17)]
                        (.small)
                        (.branch 3 []
                          (.branch 20 []
                            (.valid { r1 := (0, 0, 1), r2 := (0, 1, 0), w := (-1, 0, 0), shift := (0, 0), v1 := (2, 0, 0), v2 := (0, 0, 2), v3 := (1, 2, 0), b12 := (0, 0, 1), c12 := (2, 0, 1), b13 := (0, 1, 0), c13 := (3, 1, 0), b23 := (0, 1, 1), c23 := (1, 1, 1), u := (1, 0, 0) })
                            (.small))
                          (.small))))
                    (.cover [.plane 1 3 10 [3, 11, 17, 20]]))
                  (.cover [.plane 1 3 10 [3, 11, 17, 20], .single 15]))
                (.branch 10 [(15, .col3 2 10), (21, .nontrap4 1 2 10)]
                  (.branch 14 [(20, .nontrap4 2 12 14)]
                    (.branch 17 []
                      (.branch 3 [(9, .nontrap4 3 14 17), (11, .col3 3 17), (13, .nontrap4 3 14 17)]
                        (.small)
                        (.cover [.plane 1 4 9 [9, 11, 13]]))
                      (.cover [.plane 1 4 9 [9, 11, 13], .single 3]))
                    (.branch 13 []
                      (.branch 9 [(11, .col3 9 13)]
                        (.branch 20 [(3, .nontrap4 9 13 20), (17, .nontrap4 9 13 20)]
                          (.small)
                          (.branch 17 []
                            (.branch 3 []
                              (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 1, 0), v3 := (0, 0, 2), b12 := (1, 0, 0), c12 := (1, 2, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 1, 1), u := (0, 1, 0) })
                              (.small))
                            (.small)))
                        (.cover [.plane 1 3 10 [3, 11, 17, 20]]))
                      (.cover [.plane 1 3 10 [3, 11, 17, 20], .single 9])))
                  (.cover [.plane 0 3 9 [3, 9, 11, 13, 14, 15, 17, 20, 21]])))
              (.cover [.plane 0 3 9 [3, 9, 11, 13, 14, 15, 17, 18, 20, 21], .line 1 10 [10, 16]]))
            (.branch 10 [(15, .col3 2 10), (16, .col3 1 10), (21, .nontrap4 1 2 10)]
              (.branch 6 [(3, .nontrap4 1 2 6), (8, .col3 2 6)]
                (.branch 12 [(18, .col3 2 12), (20, .nontrap4 2 6 12)]
                  (.branch 17 []
                    (.branch 5 []
                      (.branch 11 [(9, .nontrap4 5 11 17), (14, .nontrap4 5 11 17)]
                        (.branch 13 []
                          (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 2, 0), v3 := (0, 0, 2), b12 := (1, 1, 0), c12 := (1, 2, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                          (.small))
                        (.branch 13 [(9, .nontrap4 5 13 17), (14, .nontrap4 5 13 17)]
                          (.small)
                          (.branch 9 []
                            (.branch 14 []
                              (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 2, 0), v3 := (0, 0, 2), b12 := (1, 0, 0), c12 := (1, 3, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                              (.small))
                            (.small))))
                      (.cover [.plane 1 4 9 [9, 11, 13, 14]]))
                    (.cover [.plane 1 4 9 [9, 11, 13, 14], .single 5]))
                  (.cover [.plane 0 3 9 [5, 9, 11, 13, 14, 17, 18, 20]]))
                (.cover [.plane 0 3 9 [3, 5, 8, 9, 11, 13, 14, 17, 18, 20], .single 12]))
              (.cover [.plane 0 3 9 [3, 5, 8, 9, 11, 13, 14, 15, 17, 18, 20, 21], .line 6 12 [6, 12, 16]])))))
      (.branch 4 [(5, .col3 2 4)]
        (.branch 10 [(15, .col3 2 10)]
          (.branch 0 [(6, .nontrap4 0 2 4), (7, .nontrap4 0 2 4), (8, .nontrap4 0 2 4), (16, .nontrap4 0 2 10), (19, .nontrap4 0 2 10), (21, .nontrap4 0 2 10)]
            (.cover [.plane 0 3 9 [3, 9, 11, 13, 14, 17, 18, 20], .single 12])
            (.branch 3 [(6, .nontrap4 2 3 4), (7, .nontrap4 2 3 4), (8, .nontrap4 2 3 4)]
              (.branch 16 [(9, .nontrap4 2 10 16), (21, .col3 2 16)]
                (.branch 12 [(14, .nontrap4 2 12 16), (18, .col3 2 12)]
                  (.branch 13 []
                    (.branch 19 [(11, .nontrap4 3 13 19), (17, .col3 13 19), (20, .nontrap4 3 13 19)]
                      (.small)
                      (.cover [.plane 1 3 10 [11, 17, 20]]))
                    (.cover [.plane 1 3 10 [11, 17, 20], .single 19]))
                  (.cover [.plane 0 3 9 [11, 13, 14, 17, 18, 19, 20]]))
                (.cover [.plane 0 3 9 [9, 11, 13, 14, 17, 18, 19, 20, 21], .single 12]))
              (.branch 9 [(16, .nontrap4 2 9 10), (19, .nontrap4 2 9 10), (21, .nontrap4 2 9 10)]
                (.branch 6 [(8, .col3 2 6)]
                  (.branch 12 [(18, .col3 2 12), (20, .nontrap4 2 6 12)]
                    (.branch 17 []
                      (.branch 7 [(11, .nontrap4 7 9 17), (13, .col3 7 17), (14, .nontrap4 7 9 17)]
                        (.small)
                        (.cover [.plane 1 4 9 [11, 13, 14]]))
                      (.cover [.plane 1 4 9 [11, 13, 14], .single 7]))
                    (.cover [.plane 0 3 9 [7, 11, 13, 14, 17, 18, 20]]))
                  (.cover [.plane 0 3 9 [7, 8, 11, 13, 14, 17, 18, 20], .single 12]))
                (.branch 6 [(8, .col3 2 6)]
                  (.branch 20 [(12, .nontrap4 2 6 20), (14, .nontrap4 2 6 20), (16, .nontrap4 2 6 20), (18, .nontrap4 2 6 20), (21, .nontrap4 2 6 20)]
                    (.cover [.plane 0 3 9 [7, 11, 13, 17, 19]])
                    (.branch 12 [(16, .col3 6 12), (18, .col3 2 12), (21, .nontrap4 2 6 12)]
                      (.branch 11 []
                        (.branch 14 [(13, .col3 11 14)]
                          (.branch 19 [(7, .nontrap4 11 14 19), (17, .nontrap4 11 14 19)]
                            (.small)
                            (.branch 17 []
                              (.branch 7 []
                                (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 3, 0), v3 := (0, 0, 2), b12 := (1, 1, 0), c12 := (1, 3, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 1, 1), c23 := (0, 2, 1), u := (0, 1, 0) })
                                (.small))
                              (.small)))
                          (.cover [.plane 4 7 10 [7, 13, 17, 19]]))
                        (.cover [.plane 4 7 10 [7, 13, 17, 19], .single 14]))
                      (.branch 16 [(14, .nontrap4 2 6 16), (21, .col3 2 16)]
                        (.branch 11 []
                          (.branch 18 []
                            (.branch 13 [(7, .nontrap4 11 13 18), (19, .nontrap4 11 13 18)]
                              (.branch 17 []
                                (.valid { r1 := (-1, -1, -2), r2 := (1, 1, 1), w := (0, -1, 0), shift := (4, -2), v1 := (0, 0, 2), v2 := (1, 1, 0), v3 := (2, 2, 0), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (0, 2, 1), c13 := (2, 0, 1), b23 := (1, 2, 0), c23 := (2, 1, 0), u := (1, -1, 0) })
                                (.small))
                              (.branch 17 [(7, .nontrap4 11 17 18), (19, .nontrap4 11 17 18)]
                                (.small)
                                (.branch 7 []
                                  (.branch 19 []
                                    (.valid { r1 := (-1, -1, -2), r2 := (1, 1, 1), w := (0, -1, 0), shift := (4, -2), v1 := (0, 0, 2), v2 := (1, 1, 0), v3 := (2, 2, 0), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (0, 2, 1), c13 := (2, 0, 1), b23 := (0, 3, 0), c23 := (3, 0, 0), u := (1, -1, 0) })
                                    (.small))
                                  (.small))))
                            (.cover [.plane 4 7 10 [7, 13, 17, 19]]))
                          (.cover [.plane 4 7 10 [7, 13, 17, 19], .single 18]))
                        (.cover [.plane 0 3 9 [7, 11, 13, 14, 17, 18, 19, 21]]))))
                  (.branch 12 [(18, .col3 2 12)]
                    (.branch 16 [(8, .nontrap4 2 12 16), (14, .nontrap4 2 12 16), (21, .col3 2 16)]
                      (.branch 11 []
                        (.branch 20 [(17, .col3 11 20)]
                          (.branch 7 [(13, .nontrap4 7 11 20), (19, .nontrap4 7 11 20)]
                            (.small)
                            (.branch 13 []
                              (.branch 19 []
                                (.valid { r1 := (-1, -1, -2), r2 := (1, 1, 1), w := (0, -1, 0), shift := (4, -2), v1 := (0, 0, 2), v2 := (1, 1, 0), v3 := (3, 1, 0), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (1, 1, 1), c13 := (2, 0, 1), b23 := (1, 2, 0), c23 := (3, 0, 0), u := (1, -1, 0) })
                                (.small))
                              (.small)))
                          (.cover [.plane 4 7 10 [7, 13, 17, 19]]))
                        (.cover [.plane 4 7 10 [7, 13, 17, 19], .single 20]))
                      (.cover [.plane 0 3 9 [7, 8, 11, 13, 14, 17, 19, 20, 21]]))
                    (.cover [.plane 0 3 9 [7, 8, 11, 13, 14, 17, 18, 19, 20, 21], .single 16]))))))
          (.cover [.plane 0 3 9 [0, 3, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21], .line 6 12 [6, 12, 16]]))
        (.cover [.plane 0 3 9 [0, 3, 5, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21], .line 6 12 [6, 12, 16], .single 10])))
    (.cover [.plane 0 3 9 [0, 3, 5, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21], .plane 1 4 10 [1, 4, 6, 10, 12, 16]])

def polyCert11 : PolytopeCert :=
  { minX := 0, maxX := 4, minY := 0, maxY := 4, minZ := 0, maxZ := 2
    boxCerts := [{ scale := 2, weights := [1, 1, 1, 0] }, { scale := 2, weights := [0, 3, 1, 1] }, { scale := 1, weights := [0, 0, 1, 0] }, { scale := 2, weights := [1, 4, 0, 1] }, { scale := 1, weights := [0, 1, 0, 0] }, { scale := 4, weights := [1, 0, 2, 1] }]
    vertexFuncs := [(-2, 0, 0), (2, 0, 2), (0, 2, 3), (0, 1, 4)]
    facetTriples := [((0, 0, 0), (2, 4, 0), (1, 0, 2)), ((0, 0, 0), (4, 0, 0), (2, 4, 0)), ((0, 0, 0), (4, 0, 0), (1, 0, 2)), ((4, 0, 0), (2, 4, 0), (1, 0, 2))]
    facetBlockers := [(1, 1, 1), (1, 1, 0), (1, 0, 1), (2, 1, 1)] }

def validSets11 : List (List Nat) := [[2, 3, 4, 5, 7, 8, 10, 11, 15]]

def certTree11 : CertTree :=
  .branch 3 []
    (.branch 5 [(6, .col3 3 5)]
      (.branch 10 [(16, .col3 3 10)]
        (.branch 2 [(1, .col3 2 3)]
          (.branch 8 [(0, .nontrap4 2 3 8), (14, .col3 3 8), (17, .nontrap4 2 3 8)]
            (.branch 4 []
              (.branch 15 [(9, .col3 4 15)]
                (.branch 13 [(7, .nontrap4 4 13 15), (11, .nontrap4 4 13 15), (12, .nontrap4 4 13 15)]
                  (.small)
                  (.branch 12 [(7, .nontrap4 4 12 15), (11, .nontrap4 4 12 15)]
                    (.small)
                    (.branch 11 []
                      (.branch 7 []
                        (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (3, 0), v1 := (3, 1, 0), v2 := (1, 1, 0), v3 := (1, 0, 2), b12 := (2, 0, 0), c12 := (2, 2, 0), b13 := (2, 0, 1), c13 := (2, 1, 1), b23 := (1, 0, 1), c23 := (1, 1, 1), u := (0, 1, 0) })
                        (.small))
                      (.small))))
                (.cover [.plane 2 5 7 [7, 9, 11, 12, 13]]))
              (.cover [.plane 2 5 7 [7, 9, 11, 12, 13], .single 15]))
            (.cover [.plane 0 1 4 [0, 4, 7, 9, 11, 12, 13, 14, 15, 17]]))
          (.cover [.plane 0 1 4 [0, 1, 4, 7, 9, 11, 12, 13, 14, 15, 17], .single 8]))
        (.cover [.plane 0 1 4 [0, 1, 4, 7, 9, 11, 12, 13, 14, 15, 16, 17], .single 2, .single 8]))
      (.cover [.plane 0 1 4 [0, 1, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17], .single 2, .single 8, .single 10]))
    (.cover [.plane 0 1 4 [0, 1, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17], .single 2, .single 5, .single 8, .single 10])

def polyCert12 : PolytopeCert :=
  { minX := 0, maxX := 6, minY := 0, maxY := 3, minZ := 0, maxZ := 2
    boxCerts := [{ scale := 1, weights := [1, 0, 0, 0] }, { scale := 1, weights := [0, 3, 2, 1] }, { scale := 1, weights := [0, 0, 1, 0] }, { scale := 2, weights := [1, 3, 0, 1] }, { scale := 1, weights := [0, 1, 0, 0] }, { scale := 3, weights := [1, 0, 2, 1] }]
    vertexFuncs := [(-1, -1, -1), (1, 1, 2), (0, 2, 2), (0, 1, 3)]
    facetTriples := [((0, 0, 0), (0, 3, 0), (0, 0, 2)), ((0, 0, 0), (6, 0, 0), (0, 3, 0)), ((0, 0, 0), (6, 0, 0), (0, 0, 2)), ((6, 0, 0), (0, 3, 0), (0, 0, 2))]
    facetBlockers := [(0, 1, 1), (1, 1, 0), (1, 0, 1), (1, 1, 1)] }

def validSets12 : List (List Nat) := [[1, 2, 4, 9, 10, 11, 12, 13, 14], [2, 4, 8, 10, 11, 14, 17, 18, 19], [1, 2, 3, 4, 7, 8, 10, 11, 14], [2, 4, 10, 11, 13, 14, 17, 20, 21], [2, 4, 8, 9, 10, 11, 13, 16, 18], [2, 3, 4, 8, 10, 11, 13, 16, 20], [2, 4, 8, 9, 10, 11, 17, 19, 20], [1, 2, 3, 4, 10, 11, 12, 13, 18], [1, 2, 4, 9, 10, 11, 16, 17, 18], [1, 2, 3, 4, 10, 11, 16, 17, 20]]

def certTree12 : CertTree :=
  .branch 4 []
    (.branch 2 [(5, .col3 2 4)]
      (.branch 10 [(15, .col3 2 10)]
        (.branch 6 [(0, .nontrap4 2 4 6), (1, .nontrap4 2 4 6), (3, .nontrap4 2 4 6), (17, .nontrap4 2 6 10), (20, .nontrap4 2 6 10), (22, .nontrap4 2 6 10)]
          (.branch 8 [(12, .col3 2 8)]
            (.branch 13 [(7, .nontrap4 2 8 13), (19, .col3 2 13), (21, .nontrap4 2 8 13)]
              (.branch 9 []
                (.branch 18 [(11, .nontrap4 6 9 18), (14, .col3 9 18), (16, .nontrap4 6 9 18)]
                  (.small)
                  (.cover [.plane 4 6 8 [11, 14, 16]]))
                (.cover [.plane 4 6 8 [11, 14, 16], .single 18]))
              (.cover [.plane 0 3 7 [7, 9, 11, 14, 16, 18, 19, 21]]))
            (.cover [.plane 0 3 7 [7, 9, 11, 12, 14, 16, 18, 19, 21], .single 13]))
          (.branch 11 []
            (.branch 14 [(16, .col3 11 14)]
              (.branch 0 [(1, .col3 0 2), (3, .nontrap4 0 11 14), (7, .nontrap4 0 11 14), (9, .nontrap4 0 11 14), (12, .nontrap4 0 11 14), (18, .nontrap4 0 11 14), (19, .nontrap4 0 11 14), (20, .nontrap4 0 11 14), (21, .nontrap4 0 11 14), (22, .nontrap4 0 11 14)]
                (.cover [.plane 0 1 7 [8, 13, 17]])
                (.branch 22 [(3, .nontrap4 11 14 22), (7, .nontrap4 11 14 22), (9, .nontrap4 11 14 22), (12, .nontrap4 11 14 22), (17, .col3 2 22), (18, .nontrap4 11 14 22), (19, .nontrap4 11 14 22), (20, .nontrap4 11 14 22), (21, .nontrap4 11 14 22)]
                  (.cover [.plane 0 1 7 [1, 8, 13]])
                  (.branch 9 [(3, .col3 9 14), (7, .col3 9 11), (18, .col3 9 14), (19, .nontrap4 9 11 14), (20, .col3 9 14), (21, .nontrap4 9 11 14)]
                    (.branch 12 [(8, .col3 2 12)]
                      (.branch 17 [(1, .nontrap4 2 12 17), (13, .nontrap4 2 12 17)]
                        (.small)
                        (.branch 13 []
                          (.branch 1 []
                            (.valid { r1 := (1, 0, 1), r2 := (0, 1, 0), w := (0, 0, 1), shift := (-1, 0), v1 := (0, 0, 1), v2 := (2, 0, 1), v3 := (1, 2, 0), b12 := (0, 0, 2), c12 := (2, 0, 0), b13 := (0, 1, 1), c13 := (1, 1, 0), b23 := (1, 1, 1), c23 := (2, 1, 0), u := (1, 0, -1) })
                            (.small))
                          (.small)))
                      (.cover [.plane 1 3 8 [1, 8, 13, 17]]))
                    (.branch 12 [(3, .nontrap4 11 12 14), (8, .col3 2 12), (18, .nontrap4 11 12 14), (19, .nontrap4 11 12 14), (20, .nontrap4 11 12 14), (21, .nontrap4 11 12 14)]
                      (.cover [.plane 0 1 7 [1, 7, 13, 17]])
                      (.branch 18 [(3, .col3 14 18), (7, .nontrap4 11 14 18), (20, .col3 14 18), (21, .col3 11 18)]
                        (.branch 19 [(13, .col3 2 19)]
                          (.branch 1 [(8, .nontrap4 1 2 19), (17, .nontrap4 1 2 19)]
                            (.small)
                            (.branch 8 []
                              (.branch 17 []
                                (.valid { r1 := (1, 1, 2), r2 := (0, 1, 0), w := (0, 0, 1), shift := (-3, 0), v1 := (1, 0, 1), v2 := (3, 0, 1), v3 := (1, 2, 0), b12 := (0, 0, 2), c12 := (4, 0, 0), b13 := (0, 1, 1), c13 := (2, 1, 0), b23 := (1, 1, 1), c23 := (3, 1, 0), u := (2, 0, -1) })
                                (.small))
                              (.small)))
                          (.cover [.plane 1 3 8 [1, 8, 13, 17]]))
                        (.branch 19 [(3, .nontrap4 11 14 19), (7, .nontrap4 11 14 19), (13, .col3 2 19), (20, .nontrap4 11 14 19)]
                          (.cover [.plane 0 1 7 [1, 8, 17, 21]])
                          (.branch 3 [(20, .col3 3 14), (21, .nontrap4 3 11 14)]
                            (.branch 7 []
                              (.branch 13 [(1, .nontrap4 2 7 13), (8, .nontrap4 2 7 13), (17, .nontrap4 2 7 13)]
                                (.small)
                                (.branch 17 [(1, .nontrap4 2 7 17), (8, .nontrap4 2 7 17)]
                                  (.small)
                                  (.branch 8 []
                                    (.branch 1 []
                                      (.valid { r1 := (-1, 0, -1), r2 := (0, 0, 1), w := (0, 1, 0), shift := (2, 0), v1 := (2, 1, 0), v2 := (0, 1, 0), v3 := (0, 0, 2), b12 := (1, 0, 0), c12 := (1, 2, 0), b13 := (1, 0, 1), c13 := (1, 1, 1), b23 := (0, 0, 1), c23 := (0, 1, 1), u := (0, 1, 0) })
                                      (.small))
                                    (.small))))
                              (.cover [.plane 1 3 8 [1, 8, 13, 17]]))
                            (.branch 20 [(7, .nontrap4 11 14 20)]
                              (.branch 21 []
                                (.branch 8 [(1, .nontrap4 2 8 21), (13, .nontrap4 2 8 21), (17, .nontrap4 2 8 21)]
                                  (.small)
                                  (.branch 1 [(13, .nontrap4 1 2 21), (17, .nontrap4 1 2 21)]
                                    (.small)
                                    (.branch 13 []
                                      (.branch 17 []
                                        (.valid { r1 := (-1, -2, -3), r2 := (1, 2, 2), w := (0, -1, 0), shift := (6, -4), v1 := (0, 0, 2), v2 := (2, 1, 0), v3 := (4, 1, 0), b12 := (0, 1, 1), c12 := (2, 0, 1), b13 := (1, 1, 1), c13 := (3, 0, 1), b23 := (1, 2, 0), c23 := (5, 0, 0), u := (2, -1, 0) })
                                        (.small))
                                      (.small))))
                                (.cover [.plane 1 3 8 [1, 8, 13, 17]]))
                              (.cover [.plane 0 1 7 [1, 7, 8, 13, 17, 21]])))))))))
              (.branch 8 [(12, .col3 2 8)]
                (.branch 21 [(0, .nontrap4 2 8 21), (1, .nontrap4 2 8 21), (7, .nontrap4 2 8 21), (13, .nontrap4 2 8 21), (16, .nontrap4 2 8 21), (17, .nontrap4 2 8 21), (18, .col3 11 21), (19, .nontrap4 2 8 21), (22, .nontrap4 2 8 21)]
                  (.cover [.plane 0 3 7 [3, 9, 20]])
                  (.branch 13 [(0, .nontrap4 2 8 13), (1, .col3 8 13), (7, .nontrap4 2 8 13), (17, .col3 8 13), (19, .col3 2 13), (22, .nontrap4 2 8 13)]
                    (.branch 16 []
                      (.branch 9 [(3, .nontrap4 9 11 16), (20, .nontrap4 9 11 16)]
                        (.branch 18 []
                          (.valid { r1 := (-1, -1, -2), r2 := (1, 1, 1), w := (0, -1, 0), shift := (4, -2), v1 := (0, 0, 2), v2 := (1, 1, 0), v3 := (3, 1, 0), b12 := (0, 1, 1), c12 := (1, 0, 1), b13 := (1, 1, 1), c13 := (2, 0, 1), b23 := (1, 2, 0), c23 := (3, 0, 0), u := (1, -1, 0) })
                          (.small))
                        (.branch 18 [(3, .nontrap4 11 16 18), (20, .nontrap4 11 16 18)]
                          (.small)
                          (.branch 3 []
                            (.branch 20 []
                              (.valid { r1 := (0, 0, 1), r2 := (0, 1, 0), w := (-1, 0, 0), shift := (0, 0), v1 := (3, 0, 0), v2 := (0, 0, 2), v3 := (1, 2, 0), b12 := (1, 0, 1), c12 := (2, 0, 1), b13 := (0, 1, 0), c13 := (4, 1, 0), b23 := (0, 1, 1), c23 := (1, 1, 1), u := (1, 0, 0) })
                              (.small))
                            (.small))))
                      (.cover [.plane 1 3 8 [3, 9, 18, 20]]))
                    (.branch 1 [(0, .col3 1 2), (16, .nontrap4 1 2 8), (17, .col3 1 8), (19, .nontrap4 1 2 8), (22, .nontrap4 1 2 8)]
                      (.branch 7 [(9, .col3 7 11)]
                        (.branch 18 [(3, .nontrap4 7 11 18), (20, .nontrap4 7 11 18)]
                          (.small)
                          (.branch 3 [(20, .nontrap4 3 7 11)]
                            (.small)
                            (.small)))
                        (.cover [.plane 1 3 8 [3, 9, 18, 20]]))
                      (.branch 17 [(0, .nontrap4 2 8 17), (7, .nontrap4 2 8 17), (16, .nontrap4 2 8 17), (22, .col3 2 17)]
                        (.branch 19 []
                          (.branch 18 [(3, .nontrap4 11 18 19), (9, .nontrap4 11 18 19), (20, .nontrap4 11 18 19)]
                            (.small)
                            (.branch 3 [(9, .nontrap4 3 11 19), (20, .nontrap4 3 11 19)]
                              (.small)
                              (.branch 9 []
                                (.branch 20 []
                                  (.valid { r1 := (0, 0, 1), r2 := (0, 1, 0), w := (-1, 0, 0), shift := (0, 0), v1 := (4, 0, 0), v2 := (0, 0, 2), v3 := (1, 2, 0), b12 := (1, 0, 1), c12 := (3, 0, 1), b13 := (1, 1, 0), c13 := (4, 1, 0), b23 := (0, 1, 1), c23 := (1, 1, 1), u := (1, 0, 0) })
                                  (.small))
                                (.small))))
                          (.cover [.plane 1 3 8 [3, 9, 18, 20]]))
                        (.cover [.plane 0 3 7 [0, 3, 7, 9, 16, 18, 19, 20, 22]])))))
                (.branch 13 [(19, .col3 2 13)]
                  (.branch 7 [(0, .nontrap4 2 7 13), (1, .nontrap4 2 7 13), (9, .col3 7 11), (12, .nontrap4 2 7 13), (16, .nontrap4 2 7 13), (17, .nontrap4 2 7 13), (21, .nontrap4 2 7 13), (22, .nontrap4 2 7 13)]
                    (.cover [.plane 0 3 7 [3, 18, 20]])
                    (.branch 1 [(0, .col3 1 2), (16, .nontrap4 1 2 13), (17, .col3 1 13), (21, .nontrap4 1 2 13), (22, .nontrap4 1 2 13)]
                      (.branch 12 []
                        (.branch 9 [(3, .nontrap4 9 11 12), (18, .nontrap4 9 11 12), (20, .nontrap4 9 11 12)]
                          (.small)
                          (.branch 20 [(3, .nontrap4 11 12 20), (18, .nontrap4 11 12 20)]
                            (.small)
                            (.branch 18 []
                              (.branch 3 []
                                (.valid { r1 := (0, 0, 1), r2 := (0, 1, 0), w := (-1, 0, 0), shift := (0, 0), v1 := (2, 0, 0), v2 := (0, 0, 2), v3 := (1, 2, 0), b12 := (0, 0, 1), c12 := (2, 0, 1), b13 := (0, 1, 0), c13 := (3, 1, 0), b23 := (0, 1, 1), c23 := (1, 1, 1), u := (1, 0, 0) })
                                (.small))
                              (.small))))
                        (.cover [.plane 1 3 8 [3, 9, 18, 20]]))
                      (.branch 17 [(0, .nontrap4 2 13 17), (12, .nontrap4 2 13 17), (16, .nontrap4 2 13 17), (22, .col3 2 17)]
                        (.branch 21 [(18, .col3 11 21)]
                          (.branch 9 [(3, .nontrap4 9 11 21), (20, .nontrap4 9 11 21)]
                            (.small)
                            (.branch 3 [(20, .nontrap4 3 11 21)]
                              (.small)
                              (.small)))
                          (.cover [.plane 1 3 8 [3, 9, 18, 20]]))
                        (.cover [.plane 0 3 7 [0, 3, 9, 12, 16, 18, 20, 21, 22]]))))
                  (.branch 1 [(0, .col3 1 2)]
                    (.branch 17 [(7, .nontrap4 1 2 17), (12, .nontrap4 1 2 17), (19, .nontrap4 1 2 17), (21, .nontrap4 1 2 17), (22, .col3 2 17)]
                      (.branch 16 []
                        (.branch 9 [(3, .nontrap4 9 11 16), (20, .nontrap4 9 11 16)]
                          (.branch 18 []
                            (.valid { r1 := (0, 0, 1), r2 := (0, 1, 0), w := (-1, 0, 0), shift := (0, 0), v1 := (3, 0, 0), v2 := (0, 0, 2), v3 := (1, 2, 0), b12 := (0, 0, 1), c12 := (3, 0, 1), b13 := (1, 1, 0), c13 := (3, 1, 0), b23 := (0, 1, 1), c23 := (1, 1, 1), u := (1, 0, 0) })
                            (.small))
                          (.branch 18 [(3, .nontrap4 11 16 18), (20, .nontrap4 11 16 18)]
                            (.small)
                            (.branch 3 []
                              (.branch 20 []
                                (.valid { r1 := (0, 0, 1), r2 := (0, 1, 0), w := (-1, 0, 0), shift := (0, 0), v1 := (3, 0, 0), v2 := (0, 0, 2), v3 := (1, 2, 0), b12 := (0, 0, 1), c12 := (3, 0, 1), b13 := (0, 1, 0), c13 := (4, 1, 0), b23 := (0, 1, 1), c23 := (1, 1, 1), u := (1, 0, 0) })
                                (.small))
                              (.small))))
                        (.cover [.plane 1 3 8 [3, 9, 18, 20]]))
                      (.cover [.plane 0 3 7 [3, 7, 9, 12, 16, 18, 19, 20, 21, 22]]))
                    (.cover [.plane 0 3 7 [0, 3, 7, 9, 12, 16, 18, 19, 20, 21, 22], .single 17])))))
            (.cover [.plane 0 1 7 [0, 1, 7, 8, 12, 13, 16, 17, 19, 21, 22], .plane 3 4 9 [3, 9, 14, 18, 20]])))
        (.cover [.plane 0 3 7 [0, 3, 6, 7, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22], .line 1 8 [1, 8, 13, 17]]))
      (.cover [.plane 0 3 7 [0, 3, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22], .plane 1 4 8 [1, 8, 10, 13, 17]]))
    (.cover [.plane 0 3 7 [0, 3, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22], .line 1 8 [1, 8, 13, 17], .single 2, .single 10])


structure NonVertexCert where
  pt : Pt3
  combo : List (Pt3 × Int)
deriving Repr

def nonVertCerts01 : List NonVertexCert :=
  [{ pt := (0, 0, 1), combo := [((0, 0, 0), 2), ((0, 0, 3), 1)] }, { pt := (0, 0, 2), combo := [((0, 0, 0), 1), ((0, 0, 3), 2)] }, { pt := (1, 0, 0), combo := [((0, 0, 0), 1), ((3, 1, 0), 1), ((0, -1, 0), 1)] }, { pt := (1, 0, 1), combo := [((3, 2, 3), 1), ((0, -1, 0), 2)] }, { pt := (1, 1, 2), combo := [((0, 1, 3), 2), ((3, 1, 0), 1)] }, { pt := (1, 1, 3), combo := [((0, 1, 3), 1), ((3, 2, 3), 1), ((0, 0, 3), 1)] }, { pt := (2, 1, 1), combo := [((0, 1, 3), 1), ((3, 1, 0), 2)] }, { pt := (2, 1, 2), combo := [((3, 2, 3), 2), ((0, -1, 0), 1)] }]

def nonVertCerts02 : List NonVertexCert :=
  [{ pt := (0, 0, 1), combo := [((0, 0, 0), 1), ((0, 0, 2), 1)] }, { pt := (1, 0, 0), combo := [((0, 0, 0), 2), ((4, 1, 0), 1), ((0, -1, 0), 1)] }, { pt := (1, 0, 1), combo := [((4, 1, 0), 1), ((0, -1, 0), 1), ((0, 0, 2), 2)] }, { pt := (1, 1, 2), combo := [((0, 1, 2), 2), ((4, 2, 2), 1), ((0, 0, 2), 1)] }, { pt := (2, 0, 0), combo := [((4, 1, 0), 1), ((0, -1, 0), 1)] }, { pt := (2, 1, 1), combo := [((0, 0, 0), 1), ((4, 2, 2), 1)] }, { pt := (2, 1, 2), combo := [((4, 2, 2), 1), ((0, 0, 2), 1)] }, { pt := (3, 1, 1), combo := [((4, 1, 0), 1), ((4, 2, 2), 2), ((0, -1, 0), 1)] }]

def nonVertCerts03 : List NonVertexCert :=
  [{ pt := (0, 1, 1), combo := [((0, 0, 0), 1), ((0, 2, 2), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 1), ((2, 0, 2), 1)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 1), ((2, 2, 2), 1)] }, { pt := (1, 1, 2), combo := [((0, 0, 1), 1), ((2, 2, 3), 1)] }, { pt := (1, 2, 2), combo := [((0, 2, 1), 1), ((2, 2, 3), 1)] }, { pt := (2, 1, 2), combo := [((2, 0, 1), 1), ((2, 2, 3), 1)] }]

def nonVertCerts04 : List NonVertexCert :=
  [{ pt := (1, 0, 0), combo := [((0, 0, 0), 1), ((2, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 1), ((2, 0, 0), 1), ((1, 0, 2), 2)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 3), ((4, 4, 0), 1)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 1), ((2, 4, 0), 1), ((1, 0, 2), 2)] }, { pt := (1, 2, 0), combo := [((0, 0, 0), 1), ((2, 4, 0), 1)] }, { pt := (2, 1, 0), combo := [((2, 0, 0), 3), ((2, 4, 0), 1)] }, { pt := (2, 1, 1), combo := [((2, 0, 0), 1), ((4, 4, 0), 1), ((1, 0, 2), 2)] }, { pt := (2, 2, 0), combo := [((0, 0, 0), 1), ((4, 4, 0), 1)] }, { pt := (2, 2, 1), combo := [((4, 4, 0), 1), ((2, 4, 0), 1), ((1, 0, 2), 2)] }, { pt := (2, 3, 0), combo := [((2, 0, 0), 1), ((2, 4, 0), 3)] }, { pt := (3, 2, 0), combo := [((2, 0, 0), 1), ((4, 4, 0), 1)] }, { pt := (3, 3, 0), combo := [((0, 0, 0), 1), ((4, 4, 0), 3)] }, { pt := (3, 4, 0), combo := [((4, 4, 0), 1), ((2, 4, 0), 1)] }]

def nonVertCerts05 : List NonVertexCert :=
  [{ pt := (1, 0, 0), combo := [((0, 0, 0), 1), ((2, 0, 0), 1)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 1), ((2, 0, 0), 1), ((1, 2, 0), 2)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 2), ((1, 2, 0), 1), ((3, 2, 4), 1)] }, { pt := (2, 1, 1), combo := [((2, 0, 0), 2), ((1, 2, 0), 1), ((3, 2, 4), 1)] }, { pt := (2, 1, 2), combo := [((0, 0, 0), 1), ((2, 0, 0), 1), ((3, 2, 4), 2)] }, { pt := (2, 2, 2), combo := [((1, 2, 0), 1), ((3, 2, 4), 1)] }]

def nonVertCerts06 : List NonVertexCert :=
  [{ pt := (1, 0, 0), combo := [((0, 0, 0), 1), ((2, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 1), ((2, 0, 0), 1), ((1, 0, 3), 1)] }, { pt := (1, 0, 2), combo := [((0, 0, 0), 1), ((2, 0, 0), 1), ((1, 0, 3), 4)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 2), ((3, 3, 0), 1)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 1), ((2, 3, 0), 1), ((1, 0, 3), 1)] }, { pt := (2, 1, 0), combo := [((2, 0, 0), 2), ((2, 3, 0), 1)] }, { pt := (2, 1, 1), combo := [((2, 0, 0), 1), ((3, 3, 0), 1), ((1, 0, 3), 1)] }, { pt := (2, 2, 0), combo := [((0, 0, 0), 1), ((3, 3, 0), 2)] }, { pt := (2, 2, 1), combo := [((3, 3, 0), 1), ((2, 3, 0), 1), ((1, 0, 3), 1)] }]

def nonVertCerts07 : List NonVertexCert :=
  [{ pt := (1, 0, 1), combo := [((0, 0, 0), 2), ((1, 0, 0), 2), ((3, 0, 5), 1)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 1), ((1, 0, 0), 3), ((2, 5, 0), 1)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 3), ((2, 5, 0), 1), ((3, 0, 5), 1)] }, { pt := (1, 2, 0), combo := [((0, 0, 0), 2), ((1, 0, 0), 1), ((2, 5, 0), 2)] }, { pt := (2, 0, 3), combo := [((0, 0, 0), 1), ((1, 0, 0), 1), ((3, 0, 5), 3)] }, { pt := (2, 1, 2), combo := [((1, 0, 0), 2), ((2, 5, 0), 1), ((3, 0, 5), 2)] }, { pt := (2, 2, 2), combo := [((0, 0, 0), 1), ((2, 5, 0), 2), ((3, 0, 5), 2)] }, { pt := (2, 3, 1), combo := [((1, 0, 0), 1), ((2, 5, 0), 3), ((3, 0, 5), 1)] }]

def nonVertCerts08 : List NonVertexCert :=
  [{ pt := (0, 0, 1), combo := [((0, 0, 0), 2), ((0, 0, 3), 1)] }, { pt := (0, 0, 2), combo := [((0, 0, 0), 1), ((0, 0, 3), 2)] }, { pt := (0, 1, 0), combo := [((0, 0, 0), 2), ((0, 3, 0), 1)] }, { pt := (0, 1, 1), combo := [((0, 0, 0), 1), ((0, 3, 0), 1), ((0, 0, 3), 1)] }, { pt := (0, 1, 2), combo := [((0, 3, 0), 1), ((0, 0, 3), 2)] }, { pt := (0, 2, 0), combo := [((0, 0, 0), 1), ((0, 3, 0), 2)] }, { pt := (0, 2, 1), combo := [((0, 3, 0), 2), ((0, 0, 3), 1)] }, { pt := (1, 0, 0), combo := [((0, 0, 0), 2), ((3, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 1), ((3, 0, 0), 1), ((0, 0, 3), 1)] }, { pt := (1, 0, 2), combo := [((3, 0, 0), 1), ((0, 0, 3), 2)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 1), ((3, 0, 0), 1), ((0, 3, 0), 1)] }, { pt := (1, 1, 1), combo := [((3, 0, 0), 1), ((0, 3, 0), 1), ((0, 0, 3), 1)] }, { pt := (1, 2, 0), combo := [((3, 0, 0), 1), ((0, 3, 0), 2)] }, { pt := (2, 0, 0), combo := [((0, 0, 0), 1), ((3, 0, 0), 2)] }, { pt := (2, 0, 1), combo := [((3, 0, 0), 2), ((0, 0, 3), 1)] }, { pt := (2, 1, 0), combo := [((3, 0, 0), 2), ((0, 3, 0), 1)] }]

def nonVertCerts09 : List NonVertexCert :=
  [{ pt := (1, 0, 0), combo := [((0, 0, 0), 2), ((3, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 5), ((3, 0, 0), 1), ((2, 0, 3), 3)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 4), ((3, 0, 0), 2), ((1, 3, 0), 3)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 1), ((1, 3, 0), 1), ((2, 0, 3), 1)] }, { pt := (1, 2, 0), combo := [((0, 0, 0), 2), ((3, 0, 0), 1), ((1, 3, 0), 6)] }, { pt := (2, 0, 0), combo := [((0, 0, 0), 1), ((3, 0, 0), 2)] }, { pt := (2, 0, 1), combo := [((0, 0, 0), 2), ((3, 0, 0), 4), ((2, 0, 3), 3)] }, { pt := (2, 0, 2), combo := [((0, 0, 0), 1), ((3, 0, 0), 2), ((2, 0, 3), 6)] }, { pt := (2, 1, 0), combo := [((0, 0, 0), 1), ((3, 0, 0), 5), ((1, 3, 0), 3)] }, { pt := (2, 1, 1), combo := [((3, 0, 0), 1), ((1, 3, 0), 1), ((2, 0, 3), 1)] }]

def nonVertCerts10 : List NonVertexCert :=
  [{ pt := (0, 0, 1), combo := [((0, 0, 0), 1), ((0, 0, 2), 1)] }, { pt := (0, 1, 0), combo := [((0, 0, 0), 3), ((0, 4, 0), 1)] }, { pt := (0, 1, 1), combo := [((0, 0, 0), 1), ((0, 4, 0), 1), ((0, 0, 2), 2)] }, { pt := (0, 2, 0), combo := [((0, 0, 0), 1), ((0, 4, 0), 1)] }, { pt := (0, 2, 1), combo := [((0, 4, 0), 1), ((0, 0, 2), 1)] }, { pt := (0, 3, 0), combo := [((0, 0, 0), 1), ((0, 4, 0), 3)] }, { pt := (1, 0, 0), combo := [((0, 0, 0), 3), ((4, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 1), ((4, 0, 0), 1), ((0, 0, 2), 2)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 2), ((4, 0, 0), 1), ((0, 4, 0), 1)] }, { pt := (1, 1, 1), combo := [((4, 0, 0), 1), ((0, 4, 0), 1), ((0, 0, 2), 2)] }, { pt := (1, 2, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 1), ((0, 4, 0), 2)] }, { pt := (1, 3, 0), combo := [((4, 0, 0), 1), ((0, 4, 0), 3)] }, { pt := (2, 0, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 1)] }, { pt := (2, 0, 1), combo := [((4, 0, 0), 1), ((0, 0, 2), 1)] }, { pt := (2, 1, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 2), ((0, 4, 0), 1)] }, { pt := (2, 2, 0), combo := [((4, 0, 0), 1), ((0, 4, 0), 1)] }, { pt := (3, 0, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 3)] }, { pt := (3, 1, 0), combo := [((4, 0, 0), 3), ((0, 4, 0), 1)] }]

def nonVertCerts11 : List NonVertexCert :=
  [{ pt := (1, 0, 0), combo := [((0, 0, 0), 3), ((4, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 3), ((4, 0, 0), 1), ((1, 0, 2), 4)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 5), ((4, 0, 0), 1), ((2, 4, 0), 2)] }, { pt := (1, 1, 1), combo := [((0, 0, 0), 1), ((2, 4, 0), 1), ((1, 0, 2), 2)] }, { pt := (1, 2, 0), combo := [((0, 0, 0), 1), ((2, 4, 0), 1)] }, { pt := (2, 0, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 1)] }, { pt := (2, 0, 1), combo := [((0, 0, 0), 1), ((4, 0, 0), 3), ((1, 0, 2), 4)] }, { pt := (2, 1, 0), combo := [((0, 0, 0), 3), ((4, 0, 0), 3), ((2, 4, 0), 2)] }, { pt := (2, 1, 1), combo := [((4, 0, 0), 1), ((2, 4, 0), 1), ((1, 0, 2), 2)] }, { pt := (2, 2, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 1), ((2, 4, 0), 2)] }, { pt := (2, 3, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 1), ((2, 4, 0), 6)] }, { pt := (3, 0, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 3)] }, { pt := (3, 1, 0), combo := [((0, 0, 0), 1), ((4, 0, 0), 5), ((2, 4, 0), 2)] }, { pt := (3, 2, 0), combo := [((4, 0, 0), 1), ((2, 4, 0), 1)] }]

def nonVertCerts12 : List NonVertexCert :=
  [{ pt := (0, 0, 1), combo := [((0, 0, 0), 1), ((0, 0, 2), 1)] }, { pt := (0, 1, 0), combo := [((0, 0, 0), 2), ((0, 3, 0), 1)] }, { pt := (0, 1, 1), combo := [((0, 0, 0), 1), ((0, 3, 0), 2), ((0, 0, 2), 3)] }, { pt := (0, 2, 0), combo := [((0, 0, 0), 1), ((0, 3, 0), 2)] }, { pt := (1, 0, 0), combo := [((0, 0, 0), 5), ((6, 0, 0), 1)] }, { pt := (1, 0, 1), combo := [((0, 0, 0), 2), ((6, 0, 0), 1), ((0, 0, 2), 3)] }, { pt := (1, 1, 0), combo := [((0, 0, 0), 3), ((6, 0, 0), 1), ((0, 3, 0), 2)] }, { pt := (1, 1, 1), combo := [((6, 0, 0), 1), ((0, 3, 0), 2), ((0, 0, 2), 3)] }, { pt := (1, 2, 0), combo := [((0, 0, 0), 1), ((6, 0, 0), 1), ((0, 3, 0), 4)] }, { pt := (2, 0, 0), combo := [((0, 0, 0), 2), ((6, 0, 0), 1)] }, { pt := (2, 0, 1), combo := [((0, 0, 0), 1), ((6, 0, 0), 2), ((0, 0, 2), 3)] }, { pt := (2, 1, 0), combo := [((0, 0, 0), 1), ((6, 0, 0), 1), ((0, 3, 0), 1)] }, { pt := (2, 2, 0), combo := [((6, 0, 0), 1), ((0, 3, 0), 2)] }, { pt := (3, 0, 0), combo := [((0, 0, 0), 1), ((6, 0, 0), 1)] }, { pt := (3, 0, 1), combo := [((6, 0, 0), 1), ((0, 0, 2), 1)] }, { pt := (3, 1, 0), combo := [((0, 0, 0), 1), ((6, 0, 0), 3), ((0, 3, 0), 2)] }, { pt := (4, 0, 0), combo := [((0, 0, 0), 1), ((6, 0, 0), 2)] }, { pt := (4, 1, 0), combo := [((6, 0, 0), 2), ((0, 3, 0), 1)] }, { pt := (5, 0, 0), combo := [((0, 0, 0), 1), ((6, 0, 0), 5)] }]

end EGZ3D.AKW12Certs
