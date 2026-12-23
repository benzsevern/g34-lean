module

public import HodgeLean.Foundations.Motives.CorrespondenceRationalConstantPresheafCup
public import HodgeLean.Foundations.Motives.CorrespondenceRationalConstantPresheafDeRhamProduct
public import HodgeLean.Foundations.Motives.CorrespondenceRationalConstantPresheafDeRhamRecovery
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolution

@[expose] public section

/-! # Actual singular cup compatibility with the rational de Rham map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual retained singular cup maps to the filtered holomorphic hypercohomology product. -/
theorem singularToField_deRham_cup (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (p q : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) p)
    (b : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) q) :
    fieldToDeRhamCohomology ℚ X (p + q)
      (HodgeLean.Foundations.singularToFieldCohomology ℚ X (p + q)
        (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint X)) rfl a b)) =
    holomorphicHypercohomologyProduct X p q
      (fieldToDeRhamCohomology ℚ X p (HodgeLean.Foundations.singularToFieldCohomology ℚ X p a))
      (fieldToDeRhamCohomology ℚ X q (HodgeLean.Foundations.singularToFieldCohomology ℚ X q b)) := by
  let Y := TopCat.of (ComplexPoint X)
  let S := additiveSheafificationComplexFunctor Y
  let A := nonnegativeInjectiveComplexResolution (S.obj (constantAdditivePresheafComplex Y (AddCommGrpCat.of ℚ)))
  let B := nonnegativeInjectiveComplexResolution (AlgebraicTopology.Singular.singularCochainSheafComplex ℚ Y)
  let C := nonnegativeInjectiveComplexResolution (S.obj (constantAdditivePresheafComplex Y (AddCommGrpCat.of ℂ)))
  let D := nonnegativeInjectiveComplexResolution (S.obj (holomorphicDeRhamPresheafComplex X (dim X.left)))
  let α := fieldConstantPresheafHypercohomologyEquiv X ℚ p
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X p a)
  let β := fieldConstantPresheafHypercohomologyEquiv X ℚ q
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X q b)
  letI := constantPresheafResolutionTensorComparison_quasiIso ℚ Y A A
  have hc := rationalConstantPresheaf_cup X A B p q a b
  have hd := rationalConstantPresheafToDeRham_product X A C D p q α β
  have ho := rationalConstantPresheafToDeRham_recovery X (p + q)
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X (p + q)
      (HodgeLean.Foundations.Singular.cup Y rfl a b))
  have ha := rationalConstantPresheafToDeRham_recovery X p
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X p a)
  have hb := rationalConstantPresheafToDeRham_recovery X q
    (HodgeLean.Foundations.singularToFieldCohomology ℚ X q b)
  exact ho.symm.trans ((congrArg (hypercohomologyMap X (rationalConstantPresheafToDeRhamComplexInt X)
    ((p + q : ℕ) : ℤ)) hc).trans
      (hd.trans (congrArg₂ (fun x y => holomorphicHypercohomologyProduct X p q x y) ha hb)))

end HodgeLean.Foundations.Motives
