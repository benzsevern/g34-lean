module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldConstantPresheafRecovery
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSingularAugmentationInt
public import HodgeLean.Adapters.CupCocycleSheafDefs

@[expose] public section

/-! # The actual constant-presheaf model of the retained singular comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual constant-presheaf augmentation recovers the retained singular-to-sheaf comparison. -/
theorem fieldConstantPresheaf_singularComparison (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (R : Type) [Field R] (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology R (TopCat.of (ComplexPoint X)) n) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X))))
      ComplexShape.embeddingUpNat) (n : ℤ)
      (fieldConstantPresheafHypercohomologyEquiv X R n
        (HodgeLean.Foundations.singularToFieldCohomology R X n v)) =
      HodgeLean.Adapters.singularToSheafHypercohomology X R n v := by
  let a := HodgeLean.Foundations.singularToFieldCohomology R X n v
  let c := fieldConstantPresheafHypercohomologyEquiv X R n a
  let e := (constantPresheafSheafComplexIsoInt X R).hom
  let f := constantsToSingularCochainComplexInt X R
  have h := (congrArg (fun g => hypercohomologyMap X g (n : ℤ) c)
    (constantPresheafSheafComplexIsoInt_singularAugmentation X R)).trans
      ((hypercohomologyMap_comp_apply X e f (n : ℤ) c).trans
        (congrArg (hypercohomologyMap X f (n : ℤ))
          (fieldConstantPresheafHypercohomologyEquiv_recovery X R n a)))
  refine h.trans ?_
  let C := hypercohomologyAddEquivConstantCohomology R X n
  let E := HodgeLean.Foundations.fieldHypercohomologySingularCochainAddEquiv R X (n : ℤ)
  change E (C.symm (C (E.symm (HodgeLean.Adapters.singularToSheafHypercohomology X R n v)))) = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]

end HodgeLean.Foundations.Motives
