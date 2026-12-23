module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolutionData

@[expose] public section

/-! # Actual full holomorphic tensor comparisons to specified replacements
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual full holomorphic tensor comparison to specified replacements is a quasi-isomorphism in integer degrees. -/
theorem holomorphicPresheafResolutionTensorComparison_quasiIso (X : Over (Spec ↧ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (A B : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamPresheafComplex X d))) :
    QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X))
        (holomorphicDeRhamPresheafComplex X d) (holomorphicDeRhamPresheafComplex X d)
        A.complex B.complex A.ι B.ι) ComplexShape.embeddingUpNat) := by
  let Y := TopCat.of (ComplexPoint X)
  let K := holomorphicDeRhamPresheafComplex X d
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n)) :=
    fun x n => holomorphicDeRhamPresheaf_stalk_injective X d n x
  letI := A.injective
  letI := B.injective
  letI := A.quasiIso
  letI := B.quasiIso
  apply (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
  exact additivePresheafTensorComparison_quasiIso Y K K A.complex B.complex A.ι B.ι

end HodgeLean.Foundations.Motives
