module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantAdjunction

@[expose] public section

/-! # Normalizations of field and integer complex inverse image
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The field complex inverse-image map has the canonical constant coefficient normalization. -/
theorem constantFieldInverseImagePullback_eq_iso (K : Type) [Field K]
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    constantFieldInverseImagePullback K f =
      (constantComplexInverseImageIso (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K)).hom :=
  constantComplexInverseImageIso_hom_adjunct (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of K)

/-- The source integer-complex comparison is the same canonical inverse-image normalization. -/
theorem inverseImageIntegerComplexIso_eq {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    inverseImageIntegerComplexIso f =
      constantComplexInverseImageIso (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ) := by
  rfl

end HodgeLean.Foundations.Motives
