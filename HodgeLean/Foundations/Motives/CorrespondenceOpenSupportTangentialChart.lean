module

public import HodgeLean.Foundations.Motives.CorrespondenceFlattenedSupportTangentialChart

@[expose] public section

/-! # Actual tangential charts pulled to open parametrizations of the support -/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- An actual open embedding into the original support pulls its original
flattened tangential chart back to the parametrizing space.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
def openSupportTangentialChart
    {M D : Type} [TopologicalSpace M] [TopologicalSpace D] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (i : D → S) (hi : Topology.IsOpenEmbedding i) (x : D) :
    OpenPartialHomeomorph D (Fin r → ℂ) := by
  letI : Nonempty D := ⟨x⟩
  exact (hi.toOpenPartialHomeomorph i).trans
    (flattenedSupportTangentialChart r c e S hS (i x).1 (i x).2)

end HodgeLean.Foundations.Motives
