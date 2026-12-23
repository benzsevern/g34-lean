module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitLogarithmicRawCycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.QuotientRawLogComparison
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexPointFirstCyclesIso

@[expose] public section

/-! The actual sheaf cocycle induced by the raw normalized logarithmic unit morphism. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual sheafified raw unit logarithmic map has zero singular sheaf differential, from its literal raw differential identity.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem unitLogarithmicRawSheaf_coboundary (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitLogarithmicRawSheaf X ≫
      singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1 = 0 := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  apply (sheafToPresheaf J AddCommGrpCat).map_injective
  change (unitLogarithmicRawCochainPresheaf X ≫
    toSheafify J (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 1)) ≫
      ((presheafToSheaf J AddCommGrpCat).map
        (singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 1)).hom = 0
  rw [Category.assoc,
    ← toSheafify_naturality J (singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 1),
    ← Category.assoc, unitLogarithmicRawCochain_coboundary, Limits.zero_comp]

/-- The actual sheafified raw logarithmic map retained in the specified singular one-cocycle sheaf.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def unitLogarithmicCyclesSheaf (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing ⟶
      Limits.kernel (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) :=
  Limits.kernel.lift _ (unitLogarithmicRawSheaf X) (unitLogarithmicRawSheaf_coboundary X)

/-- The actual logarithmic cocycle map retains the specified raw logarithmic sheaf representative.
Source: Mathlib CategoryTheory.Limits.kernel.lift_ι. -/
theorem unitLogarithmicCyclesSheaf_ι (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitLogarithmicCyclesSheaf X ≫
        Limits.kernel.ι (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) =
      unitLogarithmicRawSheaf X :=
  Limits.kernel.lift_ι _ _ _

/-- The actual raw logarithmic cocycle map is exactly the specified quotient class transported through the fixed first-cocycle isomorphism.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem unitLogarithmicCyclesSheaf_eq_quotient (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitLogarithmicCyclesSheaf X =
      unitRationalQuotient X ≫ (complexPointFirstCyclesIso X).hom := by
  apply (cancel_mono (Limits.kernel.ι
    (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1))).mp
  rw [unitLogarithmicCyclesSheaf_ι, Category.assoc]
  change unitLogarithmicRawSheaf X = unitRationalQuotient X ≫
    (singularQuotientClosedOne (TopCat.of (ComplexPoint X)) ≫
      Limits.kernel.ι (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1))
  rw [singularQuotientClosedOne_ι, unitRationalQuotient_comp_rawLog]

#print axioms unitLogarithmicCyclesSheaf_eq_quotient
#print axioms unitLogarithmicCyclesSheaf
#print axioms unitLogarithmicCyclesSheaf_ι
#print axioms unitLogarithmicRawSheaf_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
