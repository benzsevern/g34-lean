module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolutionData

@[expose] public section

/-! # Actual singular tensor comparison equivalences for specified replacements
-/
noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual singular tensor comparison to specified injective replacements is a quasi-isomorphism in integer degrees. -/
theorem singularPresheafResolutionTensorComparison_quasiIso (R : Type) [Field R] [CharZero R]
    (Y : TopCat.{0}) (A B : NonnegativeInjectiveComplexResolution
      (AlgebraicTopology.Singular.singularCochainSheafComplex R Y)) :
    QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison Y (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
        (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y) A.complex B.complex A.ι B.ι)
      ComplexShape.embeddingUpNat) := by
  letI := A.injective
  letI := B.injective
  letI := A.quasiIso
  letI := B.quasiIso
  apply (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
  exact singularCochainTensorComparison_quasiIso R Y A.complex B.complex A.ι B.ι

end HodgeLean.Foundations.Motives
