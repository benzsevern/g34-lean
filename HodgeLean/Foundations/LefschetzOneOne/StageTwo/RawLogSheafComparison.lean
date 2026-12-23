module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialRawLogSquare
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitRationalOneCochain

@[expose] public section

/-! The actual raw logarithmic cochain model of the specified rational unit one-cochain sheaf map. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Sheafify the actual normalized logarithmic raw cochain morphism on holomorphic units.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def unitLogarithmicRawSheaf (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing ⟶
      singularCochainSheaf ℚ (TopCat.of (ComplexPoint X)) 1 where
  hom := unitLogarithmicRawCochainPresheaf X ≫
    toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 1)

/-- The actual raw logarithmic cochain construction equals the specified normalized rational unit one-cochain map after sheafification.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem unitLogarithmicRawSheaf_eq (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitLogarithmicRawSheaf X = unitRationalOneSheaf X := by
  letI := exponential_epi X
  apply (cancel_epi (exponential X)).mp
  rw [exponential_unitRationalOne]
  apply (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    AddCommGrpCat).map_injective
  change (exponential X).hom ≫
      (unitLogarithmicRawCochainPresheaf X ≫
        toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 1)) = _
  rw [← Category.assoc, exponential_unitLogarithmicRawCochain, Category.assoc]
  exact congrArg (fun f => holomorphicRationalZeroPresheaf X ≫ f)
    (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 0))

#print axioms unitLogarithmicRawSheaf
#print axioms unitLogarithmicRawSheaf_eq
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
