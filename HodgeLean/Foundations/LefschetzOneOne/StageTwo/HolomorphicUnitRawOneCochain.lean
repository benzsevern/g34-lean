module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicUnitContinuous
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneCochain

@[expose] public section

/-! Actual raw logarithmic singular cochains of holomorphic units. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The literal raw rational singular one-cochain obtained from an actual holomorphic unit.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def holomorphicUnitRawOneCochain (U : Opens (TopCat.of (ComplexPoint X)))
    (a : ((Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))ˣ) :
    OpenCochains ℚ (TopCat.of (ComplexPoint X)) (Opposite.op U) 1 :=
  logarithmicRawOneCochain (TopCat.of (ComplexPoint X)) U (holomorphicUnitContinuous X U a)

/-- On an actual exponentiated holomorphic section the raw cochain has its literal rational endpoint coboundary on every singular one-simplex.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem holomorphicUnitRawOneCochain_exp_eval
    (U : Opens (TopCat.of (ComplexPoint X)))
    (f : (Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))
    (σ : OpenSimplex (TopCat.of (ComplexPoint X)) (Opposite.op U) 1) :
    let s := TopCat.toSSetObjEquiv ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj U)
      (Opposite.op (SimplexCategory.mk 1)) σ
    singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) (Opposite.op U) 1
        (holomorphicUnitRawOneCochain X U (expUnit X U f)) σ =
      rationalComplexRetraction (f.val (s (StdSimplex.single 1))) -
        rationalComplexRetraction (f.val (s (StdSimplex.single 0))) := by
  dsimp only
  change singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) (Opposite.op U) 1
    (logarithmicRawOneCochain _ U (holomorphicUnitContinuous X U (expUnit X U f))) σ = _
  rw [logarithmicRawOneCochain_eval]
  apply logarithmicSimplexValue_of_log _
    ⟨f.val, Analytic.an_isHolFun_continuous (Analytic.f4_analytification X) f.property⟩
  funext x
  apply Subtype.ext
  rfl

#print axioms holomorphicUnitRawOneCochain
#print axioms holomorphicUnitRawOneCochain_exp_eval
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
