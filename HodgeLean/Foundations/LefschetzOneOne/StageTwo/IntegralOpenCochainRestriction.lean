module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralGlobalComparison

@[expose] public section

/-! Literal open restriction of integral singular cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The top-open identification retains the ordinary integral cochain restriction.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem openCochainRestriction (X : TopCat.{0}) {V : Opens X} (i : V ⟶ ⊤)
    (n : ℕ)
    (φ : Module.Dual ℤ (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n)) :
    (singularCochainPresheaf ℤ X n).map i.op
      ((singularCochainComplexIsoTopOpen ℤ X).hom.f n φ) =
    (HomologicalComplex.linearDualMap
      (SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion X V))
        (ModuleCat.of ℤ ℤ))).f n φ := by
  apply LinearMap.ext
  intro c
  exact congrArg φ (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (openSingularChainToTop_comp_topOpenIso ℤ X i) n) c)

#print axioms openCochainRestriction
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
