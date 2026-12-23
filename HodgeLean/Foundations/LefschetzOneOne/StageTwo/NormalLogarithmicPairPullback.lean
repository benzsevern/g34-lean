module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneRelativeClass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RelativeCochainAmbientPullback
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawRelativeBoundaryLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawPullback

public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified raw logarithmic boundary pulls the actual normal relative class back along any actual map of an open pair to the punctured normal plane.
Source: Voisin I, Theorem 11.31; rawOneRelativeBoundary_of_lift and logarithmicRawOneCochain_pullback. -/
theorem normalPlane_raw_boundary_pullback (T : TopCat.{0}) {U V : Opens T} (i : U ⟶ V)
    (f : openInclusionPair T i ⟶ puncturedPair ℝ 2) :
    rawOneRelativeBoundary T i (logarithmicRawOneClass T U
      (normalPlaneCoordinate.comp (TopPair.Hom.snd f).hom)) =
      relativeCohomologyMap ℚ 2 f normalPlaneRelativeLogarithmicClass := by
  let b : (openRawSingularCochainComplex ℚ T V).X 1 :=
    normalPlaneLogarithmicExtension.comp (((chainPairFunctor ℚ).map f).right.f 1).hom
  let c := HomologicalComplex.cyclesMap (relativeCochainComplexMap ℚ f) 2
    normalPlaneRelativeLogarithmicCycle
  let u := normalPlaneCoordinate.comp (TopPair.Hom.snd f).hom
  have hb : (openRawSingularRestriction ℚ T i).f 1 b =
      logarithmicRawOneCochain T U u := by
    change (normalPlaneLogarithmicExtension.comp
      (((chainPairFunctor ℚ).map f).right.f 1).hom).comp
        (((chainPairFunctor ℚ).obj (openInclusionPair T i)).hom.f 1).hom = _
    rw [ambientCochain_restriction_pullback, normalPlaneLogarithmicExtension_restrict]
    exact logarithmicRawOneCochain_pullback T (TopCat.of (Fin 2 → ℝ)) U
      normalPlanePuncturedOpen (TopPair.Hom.snd f).hom normalPlaneCoordinate
  have hc : (RelativeCochainComplex ℚ (openInclusionPair T i)).iCycles 2 c =
      normalPlaneRelativeLogarithmicCochain.comp (((relativeChainFunctor ℚ).map f).f 2).hom := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (relativeCochainComplexMap ℚ f) 2)
      normalPlaneRelativeLogarithmicCycle
    change (RelativeCochainComplex ℚ (openInclusionPair T i)).iCycles 2 c =
      (relativeCochainComplexMap ℚ f).f 2
        ((RelativeCochainComplex ℚ (puncturedPair ℝ 2)).iCycles 2
          normalPlaneRelativeLogarithmicCycle) at h
    rw [normalPlaneRelativeLogarithmicCycle_ι] at h
    exact h
  have hd : (openRawSingularCochainComplex ℚ T V).d 1 2 b =
      (HomologicalComplex.linearDualMap (relativeChainProjection ℚ
        (openInclusionPair T i))).f 2
          ((RelativeCochainComplex ℚ (openInclusionPair T i)).iCycles 2 c) := by
    rw [hc]
    change (normalPlaneLogarithmicExtension.comp
      (((chainPairFunctor ℚ).map f).right.f 1).hom).comp
        (((chainPairFunctor ℚ).obj (openInclusionPair T i)).right.d 2 1).hom =
      (normalPlaneRelativeLogarithmicCochain.comp
        (((relativeChainFunctor ℚ).map f).f 2).hom).comp
        ((relativeChainProjection ℚ (openInclusionPair T i)).f 2).hom
    apply relativeCochain_differential_pullback ℚ f 1 2
    exact (relativeCochainOfAmbient_projection ℚ (puncturedPair ℝ 2) 2
      (normalPlaneLogarithmicExtension.comp
        (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1).hom)
      normalPlaneLogarithmicExtension_differential_restrict_zero).symm
  have h := rawOneRelativeBoundary_of_lift T i b (logarithmicRawOneCycle T U u) c
    (hb.trans (logarithmicRawOneCycle_ι T U u).symm) hd
  have hn := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (relativeCochainComplexMap ℚ f) 2)
    normalPlaneRelativeLogarithmicCycle
  exact h.trans hn.symm

#print axioms normalPlane_raw_boundary_pullback
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
