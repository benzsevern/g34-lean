module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldInverseImage

@[expose] public section

/-! # Field cohomology and exact inverse image
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual field-to-de Rham comparison is compatible with inverse-image hypercohomology. -/
theorem fieldToDeRhamCohomology_inverseImage (K : Type) [Field K] [Algebra K ℂ]
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (n : ℕ) (a : H^n(Y; K)) :
    hypercohomologyInverseImagePullback f (deRhamInverseImagePullback f) n
        (fieldToDeRhamCohomology K Y n a) =
      fieldToDeRhamCohomology K X n
        (hypercohomologyAddEquivConstantCohomology K X n
          (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback K f) n
            ((hypercohomologyAddEquivConstantCohomology K Y n).symm a))) := by
  simpa only [fieldToDeRhamCohomology, AddMonoidHom.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, AddEquiv.symm_apply_apply] using
    hypercohomologyFieldToDeRham_naturality K f (n : ℤ)
      ((hypercohomologyAddEquivConstantCohomology K Y n).symm a)

end HodgeLean.Foundations.Motives
