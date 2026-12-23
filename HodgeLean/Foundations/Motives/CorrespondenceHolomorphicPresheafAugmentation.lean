module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafComplexProduct

@[expose] public section

/-! # The actual constant augmentation of holomorphic presheaf complexes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The existing constant holomorphic zero-forms give an augmentation before sheafification. -/
def constantsToHolomorphicDeRhamPresheafComplex (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ) ⟶
      holomorphicDeRhamPresheafComplex X d :=
  (CochainComplex.fromSingle₀Equiv (holomorphicDeRhamPresheafComplex X d)
    (TopCat.Presheaf.const (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ))).symm
      ⟨constantsToHolomorphicDeRhamZero X d, by
        rw [holomorphicDeRhamPresheafComplex_d]
        exact constantsToHolomorphicDeRhamZero_comp_differential X d⟩

end HodgeLean.Foundations.Motives
