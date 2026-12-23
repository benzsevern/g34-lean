module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientNormalization

@[expose] public section

/-! # The actual lifted-integer source of sheaf cohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Integer inverse image respects the lifted-integer source normalization used by sheaf cohomology. -/
theorem inverseImageIntegerComplexIso_singleULift {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    (inverseImageIntegerComplexIso f).hom ≫
        (constantIntegerSheafComplexIntIsoSingleULift X).hom =
      ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (constantIntegerSheafComplexIntIsoSingleULift Y).hom ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapCochainComplexSingleFunctor 0).hom.app
          ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of (ULift ℤ))) ≫
        (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
            (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of (ULift ℤ))).hom := by
  rw [inverseImageIntegerComplexIso_eq]
  have h := constantComplexInverseImageIso_single_coefficients
    (TopCat.ofHom (Point.continuousMap f))
    (V := AddCommGrpCat.of ℤ) (W := AddCommGrpCat.of (ULift.{0} ℤ))
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv
  simpa only [constantIntegerSheafComplexIntIsoSingleULift, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] using h

end HodgeLean.Foundations.Motives
