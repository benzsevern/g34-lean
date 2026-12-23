module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicUnitRawOneCochain

@[expose] public section

/-! Actual open restrictions of logarithmic holomorphic unit cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Actual holomorphic unit restriction agrees with raw singular-cochain restriction on every analytic open inclusion.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem holomorphicUnitRawOneCochain_restrict
    {U V : Opens (TopCat.of (ComplexPoint X))} (i : V ⟶ U)
    (a : ((Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))ˣ) :
    (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 1).map i.op
        (holomorphicUnitRawOneCochain X U a) =
      holomorphicUnitRawOneCochain X V
        (Units.map (((Analytic.f4_analytification X).atlas.holSheafRing).obj.map i.op).hom.toMonoidHom a) := by
  apply (singularCochainEquivSimplexFunction ℚ (TopCat.of (ComplexPoint X))
    (Opposite.op V) 1).injective
  funext σ
  change singularCochainToSimplexFunction ℚ _ _ 1
    ((singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 1).map i.op
      (holomorphicUnitRawOneCochain X U a)) σ =
      singularCochainToSimplexFunction ℚ _ _ 1
        (holomorphicUnitRawOneCochain X V
          (Units.map (((Analytic.f4_analytification X).atlas.holSheafRing).obj.map i.op).hom.toMonoidHom a)) σ
  erw [singularCochainToSimplexFunction_naturality]
  change singularCochainToSimplexFunction ℚ _ _ 1
    (holomorphicUnitRawOneCochain X U a)
      (openSimplexMap (TopCat.of (ComplexPoint X)) i.op 1 σ) = _
  dsimp only [holomorphicUnitRawOneCochain]
  erw [logarithmicRawOneCochain_eval, logarithmicRawOneCochain_eval]
  rfl

#print axioms holomorphicUnitRawOneCochain_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
