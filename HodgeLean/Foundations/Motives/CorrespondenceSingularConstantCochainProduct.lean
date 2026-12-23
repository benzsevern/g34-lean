module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularZeroAugmentationUnit

@[expose] public section

/-! # Multiplication of the actual constant singular cochains
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual constant zero-cochain augmentation preserves ring multiplication. -/
theorem constantSingularZeroCochain_mul (R : Type) [CommRing R] (Y : TopCat.{0})
    (U : (Opens Y)ᵒᵖ) (a b : R) :
    HodgeLean.Foundations.Singular.cupCochain ((Opens.toTopCat Y).obj U.unop) 0 0
      (AlgebraicTopology.Singular.constantSingularZeroCochain R Y U a)
      (AlgebraicTopology.Singular.constantSingularZeroCochain R Y U b) =
    AlgebraicTopology.Singular.constantSingularZeroCochain R Y U (a * b) := by
  change HodgeLean.Foundations.Singular.cupCochain ((Opens.toTopCat Y).obj U.unop) 0 0
    (a • (AlgebraicTopology.Singular.openZeroAugmentation R Y U).hom)
    (b • (AlgebraicTopology.Singular.openZeroAugmentation R Y U).hom) =
    (a * b) • (AlgebraicTopology.Singular.openZeroAugmentation R Y U).hom
  rw [singularOpenZeroAugmentation_eq_unit]
  exact HodgeLean.Foundations.Singular.cupCochain_constants _ a b

end HodgeLean.Foundations.Motives
