module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldConstantPresheafSingularComparison
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSingularAugmentationQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceSingularAugmentationHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondenceSingularComparisonCup

@[expose] public section

/-! # The actual rational cup in the constant-presheaf hypercohomology model
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained singular cup becomes the actual constant-source hypercohomology product. -/
theorem rationalConstantPresheaf_cup (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℚ))))
    (B : NonnegativeInjectiveComplexResolution
      (AlgebraicTopology.Singular.singularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))))
    (p q : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) p)
    (b : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) q) :
    letI := constantPresheafResolutionTensorComparison_quasiIso ℚ (TopCat.of (ComplexPoint X)) A A
    fieldConstantPresheafHypercohomologyEquiv X ℚ (p + q)
      (HodgeLean.Foundations.singularToFieldCohomology ℚ X (p + q)
        (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint X)) rfl a b)) =
    presheafHypercohomologyProduct X A (constantPresheafComplexProduct ℚ _) p q
      (fieldConstantPresheafHypercohomologyEquiv X ℚ p
        (HodgeLean.Foundations.singularToFieldCohomology ℚ X p a))
      (fieldConstantPresheafHypercohomologyEquiv X ℚ q
        (HodgeLean.Foundations.singularToFieldCohomology ℚ X q b)) := by
  let Y := TopCat.of (ComplexPoint X)
  let f := HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor Y).map (constantsToSingularCochainPresheafComplex ℚ Y))
      ComplexShape.embeddingUpNat
  let α := fieldConstantPresheafHypercohomologyEquiv X ℚ p
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X p a)
  let β := fieldConstantPresheafHypercohomologyEquiv X ℚ q
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X q b)
  letI := constantPresheafResolutionTensorComparison_quasiIso ℚ Y A A
  letI := singularPresheafResolutionTensorComparison_quasiIso ℚ Y B B
  letI : QuasiIso f := constantPresheafSingularAugmentation_quasiIso X ℚ
  apply (hypercohomologyQuasiIsoLinearEquiv X f ((p + q : ℕ) : ℤ)).injective
  let P := presheafHypercohomologyProduct X B (singularCochainPresheafComplexProduct ℚ Y) p q
  have ha := fieldConstantPresheaf_singularComparison X ℚ p a
  have hb := fieldConstantPresheaf_singularComparison X ℚ q b
  have hc := fieldConstantPresheaf_singularComparison X ℚ (p + q)
    (HodgeLean.Foundations.Singular.cup Y rfl a b)
  have hm := constantsToSingularCochainPresheafComplex_hypercohomology_product X ℚ A B p q α β
  exact hc.trans ((singularToSheafHypercohomology_cup X B p q a b).trans
    ((congrArg₂ (fun x y => P x y) ha.symm hb.symm).trans hm.symm))

end HodgeLean.Foundations.Motives
