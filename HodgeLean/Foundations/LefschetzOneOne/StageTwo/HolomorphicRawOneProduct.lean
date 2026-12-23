module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicUnitRawOneCochain
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogIncrementProduct

@[expose] public section

/-! Actual multiplicativity of raw holomorphic logarithmic cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Multiplication of actual holomorphic units adds their actual raw rational singular one-cochains.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem holomorphicUnitRawOneCochain_mul
    (U : Opens (TopCat.of (ComplexPoint X)))
    (a b : ((Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))ˣ) :
    holomorphicUnitRawOneCochain X U (a * b) =
      holomorphicUnitRawOneCochain X U a + holomorphicUnitRawOneCochain X U b := by
  apply (singularCochainEquivSimplexFunction ℚ (TopCat.of (ComplexPoint X))
    (Opposite.op U) 1).injective
  funext σ
  change singularCochainToSimplexFunction ℚ _ _ 1
    (holomorphicUnitRawOneCochain X U (a * b)) σ =
      singularCochainToSimplexFunction ℚ _ _ 1 (holomorphicUnitRawOneCochain X U a) σ +
        singularCochainToSimplexFunction ℚ _ _ 1 (holomorphicUnitRawOneCochain X U b) σ
  dsimp only [holomorphicUnitRawOneCochain]
  rw [logarithmicRawOneCochain_eval, logarithmicRawOneCochain_eval,
    logarithmicRawOneCochain_eval]
  let p := ((TopCat.toSSetObjEquiv ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj U)
    (Opposite.op (SimplexCategory.mk 1))) σ).comp (toContinuousMap StdSimplex.homeomorphI.symm)
  change rationalLogIncrement (puncturedPathProduct
      ((holomorphicUnitContinuous X U a).comp p) ((holomorphicUnitContinuous X U b).comp p)) =
    rationalLogIncrement ((holomorphicUnitContinuous X U a).comp p) +
      rationalLogIncrement ((holomorphicUnitContinuous X U b).comp p)
  exact rationalLogIncrement_product _ _

#print axioms holomorphicUnitRawOneCochain_mul
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
