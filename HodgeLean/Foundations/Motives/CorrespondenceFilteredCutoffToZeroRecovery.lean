module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffToZeroFull
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffZeroIso

@[expose] public section

/-! # Recovery of actual cutoff classes at zero cutoff
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Inverting the zero-cutoff inclusion on a full-complex image recovers the canonical zero-cutoff image. -/
theorem filteredHolomorphicDeRhamCutoffToZero_hypercohomology
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) (n : ℤ)
    (α : ℍ^n(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p)) :
    letI := filteredHolomorphicDeRhamSheafToFullInt_zero_isIso X
    hypercohomologyMap X (inv (filteredHolomorphicDeRhamSheafToFullInt X 0)) n
      (hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X p) n α) =
    hypercohomologyMap X (filteredHolomorphicDeRhamCutoffToZeroInt X (dim X.left) p) n α := by
  letI := filteredHolomorphicDeRhamSheafToFullInt_zero_isIso X
  have h := congrArg (fun f => f ≫ inv (filteredHolomorphicDeRhamSheafToFullInt X 0))
    (filteredHolomorphicDeRhamCutoffToZero_full X p)
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
  rw [← hypercohomologyMap_comp_apply, ← h]

end HodgeLean.Foundations.Motives
