module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamInverseImage

@[expose] public section

/-! # Exact inverse image on analytic hypercohomology
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

/-- The existing localized morphism model for analytic hypercohomology. -/
def hypercohomologyDerivedEquiv (X : Over (Spec ↧ℂ))
    (K : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (n : ℤ) :
    ℍ^n(X; K) ≃ ShiftedHom
      (DerivedCategory.Q.obj (constantIntegerSheafComplexInt X))
      (DerivedCategory.Q.obj K) n :=
  Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q

/-- The actual integer constant complex is preserved by sheaf inverse image. -/
def inverseImageIntegerComplexIso {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (constantIntegerSheafComplexInt Y) ≅
        constantIntegerSheafComplexInt X := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  exact (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (constantIntegerSheafComplexIntIsoSingle Y) ≪≫
    (F.mapCochainComplexSingleFunctor 0).app
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj (AddCommGrpCat.of ℤ)) ≪≫
    (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).mapIso
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
        (TopCat.ofHom (Point.continuousMap f)) (AddCommGrpCat.of ℤ)) ≪≫
    (constantIntegerSheafComplexIntIsoSingle X).symm

/-- The hypercohomology pullback induced by an actual inverse-image map of complexes. -/
def hypercohomologyInverseImagePullback {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    {K : CochainComplex (AnalyticAdditiveSheaf Y) ℤ}
    {L : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (u : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ L) (n : ℤ) (α : ℍ^n(Y; K)) : ℍ^n(X; L) := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  let s : DerivedCategory.Q.obj (constantIntegerSheafComplexInt X) ⟶
      F.mapDerivedCategory.obj (DerivedCategory.Q.obj (constantIntegerSheafComplexInt Y)) :=
    DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
      F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y)
  let t : F.mapDerivedCategory.obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj L :=
    F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map u
  let β := (hypercohomologyDerivedEquiv Y K n α).map F.mapDerivedCategory
  exact (hypercohomologyDerivedEquiv X L n).symm
    ((ShiftedHom.mk₀ (0 : ℤ) rfl s).comp
      (β.comp (ShiftedHom.mk₀ (0 : ℤ) rfl t) (zero_add n)) (add_zero n))

/-- The localized hypercohomology comparison respects postcomposition of complexes. -/
theorem hypercohomologyDerivedEquiv_map (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (u : K ⟶ L)
    (n : ℤ) (α : ℍ^n(X; K)) :
    hypercohomologyDerivedEquiv X L n (hypercohomologyMap X u n α) =
      hypercohomologyDerivedEquiv X K n α ≫ (DerivedCategory.Q.map u)⟦n⟧' := by
  change (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q)
    (α.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X)
      (0 : ℤ) rfl u) (zero_add n)) = _
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
    ShiftedHom.comp_mk₀]
  rfl


end HodgeLean.Foundations.Motives
