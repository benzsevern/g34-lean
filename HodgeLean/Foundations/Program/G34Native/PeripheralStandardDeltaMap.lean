module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPoles
public import HodgeLean.Foundations.Program.G34Native.LiftedDeltaIncidence

@[expose] public section

/-! # The arbitrary-rank standard sphere incidence map -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- All standard faces have the literal oriented combinatorial indices. -/
theorem peripheral_standard_faces (n : ℕ) :
    ∀ τ, hg5_face (peripheralStandardTriangle n τ) 0 =
        liftedEdge (peripheralStandardTriangle n) (hg2_face0 (fun _ => (1 : Unit)) τ) ∧
      hg5_face (peripheralStandardTriangle n τ) 1 =
        liftedEdge (peripheralStandardTriangle n) (hg2_face1 τ) ∧
      hg5_face (peripheralStandardTriangle n τ) 2 =
        liftedEdge (peripheralStandardTriangle n) (hg2_face2 τ) := by
  apply lifted_faces_of_B
  · intro i x
    cases x
    exact (peripheral_standard_sector_faces n i).1
  · intro i x
    cases x
    exact (peripheral_standard_arc_faces n i).2.trans
      (peripheral_standard_arc_faces n (finRotate (n + 2) i)).1.symm
  · intro i x
    cases x
    exact (peripheral_standard_sector_faces n i).2

/-- All standard edges have the combinatorial source and target vertices. -/
theorem peripheral_standard_ends (n : ℕ) :
    ∀ ε, liftedEdge (peripheralStandardTriangle n) ε 0 =
        liftedVert (by omega) (fun _ : Fin (n + 2) => (1 : Unit))
          (peripheralStandardTriangle n) (hg2_src (fun _ => (1 : Unit)) ε) ∧
      liftedEdge (peripheralStandardTriangle n) ε 1 =
        liftedVert (by omega) (fun _ : Fin (n + 2) => (1 : Unit))
          (peripheralStandardTriangle n) (hg2_tgt (fun _ => (1 : Unit)) ε) := by
  apply lifted_ends_of_vertices
  · intro i x
    exact (peripheral_standard_poles n i ⟨0, by omega⟩).1
  · intro i x
    rfl
  · intro i x
    exact (peripheral_standard_poles n i ⟨0, by omega⟩).2

/-- The explicit standard characteristic maps, at every puncture count at least two.
Source: G32 Figure 1, generalized wedge and cone construction; Hatcher §2.2. -/
def peripheralStandardDelta (n : ℕ) :
    hg8_DeltaMap (fun _ : Fin (n + 2) => (1 : Unit)) (OnePoint ℂ) :=
  liftedDeltaMap (by omega) (fun _ => (1 : Unit)) (peripheralStandardTriangle n)
    (peripheral_standard_faces n) (peripheral_standard_ends n)

#print axioms peripheralStandardDelta
#print axioms peripheral_standard_ends
#print axioms peripheral_standard_faces

end HodgeLean.Foundations.Program.G34Native
