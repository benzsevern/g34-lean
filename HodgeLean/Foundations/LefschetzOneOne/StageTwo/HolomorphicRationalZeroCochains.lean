module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalComplexRetraction
public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainDescent

@[expose] public section

/-! Pointwise rational zero-cochains of actual holomorphic sections. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Apply the rational additive coefficient retraction to literal holomorphic section values.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def holomorphicRationalFunctionPresheaf (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (holomorphicSheaf X).obj ⟶ functionPresheaf ℚ (TopCat.of (ComplexPoint X)) where
  app U := AddCommGrpCat.ofHom
    { toFun := fun f x => rationalComplexRetraction (f.val x)
      map_zero' := by funext x; exact map_zero _
      map_add' := by intro f g; funext x; exact map_add _ _ _ }
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    funext x
    rfl

/-- The pointwise map transported through the actual singular zero-simplex identification.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def holomorphicRationalZeroPresheaf (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (holomorphicSheaf X).obj ⟶ singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 0 :=
  holomorphicRationalFunctionPresheaf X ≫
    (singularZeroCochainPresheafIsoFunction ℚ (TopCat.of (ComplexPoint X))).inv

#print axioms holomorphicRationalFunctionPresheaf
#print axioms holomorphicRationalZeroPresheaf
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
