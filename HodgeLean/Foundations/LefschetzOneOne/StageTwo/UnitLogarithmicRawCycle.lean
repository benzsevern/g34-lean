module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitLogarithmicRawPresheaf
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawCocycle

@[expose] public section

/-! The actual raw unit logarithmic presheaf morphism takes values in singular one-cocycles. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw logarithmic morphism on holomorphic units has zero raw singular differential.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem unitLogarithmicRawCochain_coboundary (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitLogarithmicRawCochainPresheaf X ≫
      singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 1 = 0 := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  exact logarithmicRawOneCochain_coboundary (TopCat.of (ComplexPoint X)) U.unop
    (holomorphicUnitContinuous X U.unop a.toMul)

/-- The actual raw logarithmic unit morphism, retained in the actual presheaf kernel of the singular one-cochain differential.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def unitLogarithmicRawCyclesPresheaf (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    (unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing).obj ⟶
      Limits.kernel (singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) :=
  Limits.kernel.lift _ (unitLogarithmicRawCochainPresheaf X)
    (unitLogarithmicRawCochain_coboundary X)

/-- The actual raw cycle morphism retains its specified literal cochain map under kernel inclusion.
Source: Mathlib CategoryTheory.Limits.kernel.lift_ι. -/
theorem unitLogarithmicRawCyclesPresheaf_ι (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitLogarithmicRawCyclesPresheaf X ≫
        Limits.kernel.ι (singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) =
      unitLogarithmicRawCochainPresheaf X :=
  Limits.kernel.lift_ι _ _ _

#print axioms unitLogarithmicRawCyclesPresheaf
#print axioms unitLogarithmicRawCyclesPresheaf_ι
#print axioms unitLogarithmicRawCochain_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
