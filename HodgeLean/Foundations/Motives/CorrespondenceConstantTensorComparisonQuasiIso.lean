module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolutionData

@[expose] public section

/-! # Actual constant tensor comparisons to injective replacements
-/
noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual characteristic-zero constant tensor comparison to specified replacements is a quasi-isomorphism in integer degrees. -/
theorem constantPresheafResolutionTensorComparison_quasiIso (R : Type) [Field R] [CharZero R]
    (Y : TopCat.{0})
    (A B : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor Y).obj (constantAdditivePresheafComplex Y (AddCommGrpCat.of R)))) :
    QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison Y (constantAdditivePresheafComplex Y (AddCommGrpCat.of R))
        (constantAdditivePresheafComplex Y (AddCommGrpCat.of R)) A.complex B.complex A.ι B.ι)
      ComplexShape.embeddingUpNat) := by
  let K := constantAdditivePresheafComplex Y (AddCommGrpCat.of R)
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n)) :=
    fun x n => constantAdditivePresheafComplex_stalk_injective R Y n x
  letI := A.injective
  letI := B.injective
  letI := A.quasiIso
  letI := B.quasiIso
  apply (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
  exact additivePresheafTensorComparison_quasiIso Y K K A.complex B.complex A.ι B.ι

end HodgeLean.Foundations.Motives
