module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskMap

@[expose] public section

/-! # Distinguished point of the original compressed normal disk -/
noncomputable section
namespace HodgeLean.Foundations.Motives

/-- The zero parameter maps to the specified original support point.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
theorem compressedNormalDiskMap_zero {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x : M)
    (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (V : Set (Fin c → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin c → ℂ) ρ ⊆ V) :
    compressedNormalDiskMap r c e S hS x V hV ρ hρ hball 0 = x := by
  rw [compressedNormalDiskMap_apply, zero_add, OpenPartialHomeomorph.univBall_apply_zero]
  have he : ((e x).1, (0 : Fin c → ℂ)) = e x := Prod.ext rfl hx0.symm
  rw [he, e.left_inv hx]

end HodgeLean.Foundations.Motives
