module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneLogarithmicCochain

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- An actual ambient one-cochain extending the normal logarithmic cocycle, using the split singular-chain inclusion.
Source: Bredon, Sheaf Theory, III.1; HodgeConjecture relativeChainMap_isSplitMono. -/
def normalPlaneLogarithmicExtension :
    Module.Dual ℚ (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.X 1) :=
  (logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ)) normalPlanePuncturedOpen
    normalPlaneCoordinate).comp
      (relativeChainMap_isSplitMono ℚ (puncturedPair ℝ 2) 1).exists_splitMono.some.retraction.hom

/-- The ambient extension restricts to the specified raw logarithmic cochain without a change of sign or scale.
Source: HodgeConjecture relativeChainMap_isSplitMono. -/
theorem normalPlaneLogarithmicExtension_restrict :
    normalPlaneLogarithmicExtension.comp
      (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).hom.f 1).hom =
      logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ)) normalPlanePuncturedOpen
        normalPlaneCoordinate := by
  apply LinearMap.ext
  intro x
  let sm := (relativeChainMap_isSplitMono ℚ (puncturedPair ℝ 2) 1).exists_splitMono.some
  have h := ConcreteCategory.congr_hom sm.id x
  exact congrArg (logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ))
    normalPlanePuncturedOpen normalPlaneCoordinate) h

/-- The differential of the actual ambient logarithmic extension evaluates positively on the retained standard normal simplex.
Source: Bredon, Sheaf Theory, III.1; standardNormalBoundaryChain_inclusion. -/
theorem normalPlaneLogarithmicExtension_differential_simplex :
    normalPlaneLogarithmicExtension
      ((((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1).hom
        ((standardAmbientSimplexChain ℚ 2).hom 1)) = 1 := by
  have h := ConcreteCategory.congr_hom (standardNormalBoundaryChain_inclusion ℚ 1) 1
  have he := congrArg normalPlaneLogarithmicExtension h
  have hr := congrFun (congrArg DFunLike.coe normalPlaneLogarithmicExtension_restrict)
    ((standardNormalBoundaryChain ℚ 1).hom 1)
  change normalPlaneLogarithmicExtension
      ((((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).hom.f 1).hom
        ((standardNormalBoundaryChain ℚ 1).hom 1)) =
    logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ)) normalPlanePuncturedOpen
      normalPlaneCoordinate ((standardNormalBoundaryChain ℚ 1).hom 1) at hr
  exact he.symm.trans (hr.trans normalPlane_logarithmic_cochain_boundary)

#print axioms normalPlaneLogarithmicExtension_differential_simplex
#print axioms normalPlaneLogarithmicExtension_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
