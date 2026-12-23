module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneLogarithmicExtension
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawCocycle

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The ambient logarithmic differential vanishes on punctured normal chains, so it is a relative cochain.
Source: Bredon, Sheaf Theory, III.1; logarithmicRawOneCochain_coboundary. -/
theorem normalPlaneLogarithmicExtension_differential_restrict_zero :
    (normalPlaneLogarithmicExtension.comp
      (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1).hom).comp
      (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).hom.f 2).hom = 0 := by
  apply LinearMap.ext
  intro x
  let f := ((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).hom
  have h := ConcreteCategory.congr_hom (f.comm 2 1) x
  simp only [ConcreteCategory.comp_apply] at h
  change normalPlaneLogarithmicExtension (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1 (f.f 2 x)) = 0
  rw [h]
  have hr := congrFun (congrArg DFunLike.coe normalPlaneLogarithmicExtension_restrict)
    (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).left.d 2 1 x)
  change normalPlaneLogarithmicExtension (f.f 1 (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).left.d 2 1 x)) =
    logarithmicRawOneCochain (TopCat.of (Fin 2 → ℝ)) normalPlanePuncturedOpen
      normalPlaneCoordinate (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).left.d 2 1 x) at hr
  rw [hr]
  have hc := logarithmicRawOneCochain_coboundary (TopCat.of (Fin 2 → ℝ))
    normalPlanePuncturedOpen normalPlaneCoordinate
  exact congrArg (fun c : OpenCochains ℚ (TopCat.of (Fin 2 → ℝ))
    (Opposite.op normalPlanePuncturedOpen) 2 => c x) hc

#print axioms normalPlaneLogarithmicExtension_differential_restrict_zero
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
