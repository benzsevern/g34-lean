module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalLogarithmicPairPullback
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalCoordinateUnit
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalLogarithmicClass

public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified raw boundary of a pulled-back literal complex normal coordinate is the pullback of the actual complex normal logarithmic class.
Source: Voisin I, Theorem 11.31; normalPlane_raw_boundary_pullback. -/
theorem complexNormal_raw_boundary_pullback (T : TopCat.{0}) {U V : Opens T} (i : U ⟶ V)
    (f : openInclusionPair T i ⟶ puncturedPair ℂ 1) :
    rawOneRelativeBoundary T i (logarithmicRawOneClass T U
      (complexNormalCoordinateUnit.comp (TopPair.Hom.snd f).hom)) =
      relativeCohomologyMap ℚ 2 f complexNormalRelativeLogarithmicClass := by
  have hu : normalPlaneCoordinate.comp
      (TopPair.Hom.snd (f ≫ (standardComplexRealPairIso 1).hom)).hom =
      complexNormalCoordinateUnit.comp (TopPair.Hom.snd f).hom := by
    apply ContinuousMap.ext
    intro z
    exact complexNormalCoordinateUnit_real_transport (TopPair.Hom.snd f z)
  have h := normalPlane_raw_boundary_pullback T i (f ≫ (standardComplexRealPairIso 1).hom)
  erw [hu] at h
  refine h.trans ?_
  change relativeCohomologyMap ℚ 2 (f ≫ (standardComplexRealPairIso 1).hom)
      normalPlaneRelativeLogarithmicClass =
    relativeCohomologyMap ℚ 2 f
      (relativeCohomologyMap ℚ 2 (standardComplexRealPairIso 1).hom
        normalPlaneRelativeLogarithmicClass)
  rw [relativeCohomologyMap_comp, LinearMap.comp_apply]

/-- The specified raw boundary of a pulled-back literal normal coordinate has the fixed positive complex normal normalization.
Source: Voisin I, Theorem 11.31; complexNormalRelativeLogarithmicClass_eq_normalizedCoclass. -/
theorem complexNormal_raw_boundary_normalized (T : TopCat.{0}) {U V : Opens T} (i : U ⟶ V)
    (f : openInclusionPair T i ⟶ puncturedPair ℂ 1) :
    rawOneRelativeBoundary T i (logarithmicRawOneClass T U
      (complexNormalCoordinateUnit.comp (TopPair.Hom.snd f).hom)) =
      relativeCohomologyMap ℚ 2 f
        (normalizedRelativeCoclass (standardComplexLocalClass ℚ 1)
          (standardComplexLocalClass_ne_zero_for_chart 1)) := by
  exact (complexNormal_raw_boundary_pullback T i f).trans
    (congrArg (relativeCohomologyMap ℚ 2 f)
      complexNormalRelativeLogarithmicClass_eq_normalizedCoclass)

#print axioms complexNormal_raw_boundary_normalized
#print axioms complexNormal_raw_boundary_pullback
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
