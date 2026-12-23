module

public import HodgeLean.Foundations.Motives.CorrespondenceShiftedTransport

@[expose] public section

/-! # Naturality of exact inverse image on hypercohomology
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

/-- In the derived category, pullback is literal composition with the comparison maps. -/
theorem hypercohomologyInverseImagePullback_derived {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    {K : CochainComplex (AnalyticAdditiveSheaf Y) ℤ}
    {L : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (u : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ L) (n : ℤ) (α : ℍ^n(Y; K)) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
    hypercohomologyDerivedEquiv X L n (hypercohomologyInverseImagePullback f u n α) =
      (DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
        F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y)) ≫
      ((hypercohomologyDerivedEquiv Y K n α).map F.mapDerivedCategory) ≫
      (F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map u)⟦n⟧' := by
  simp only [hypercohomologyInverseImagePullback, Equiv.apply_symm_apply,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]

/-- A commuting square of inverse-image complex maps induces a commuting hypercohomology square. -/
theorem hypercohomologyInverseImagePullback_naturality {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    {K₀ K₁ : CochainComplex (AnalyticAdditiveSheaf Y) ℤ}
    {L₀ L₁ : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (v : K₀ ⟶ K₁) (w : L₀ ⟶ L₁)
    (u₀ : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K₀ ⟶ L₀)
    (u₁ : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K₁ ⟶ L₁)
    (h : ((TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map v ≫ u₁ = u₀ ≫ w)
    (n : ℤ) (α : ℍ^n(Y; K₀)) :
    hypercohomologyInverseImagePullback f u₁ n (hypercohomologyMap Y v n α) =
      hypercohomologyMap X w n (hypercohomologyInverseImagePullback f u₀ n α) := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))
  have hd : F.mapDerivedCategory.map (DerivedCategory.Q.map v) ≫
      F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map u₁ =
      F.mapDerivedCategoryFactors.hom.app K₀ ≫
        DerivedCategory.Q.map u₀ ≫ DerivedCategory.Q.map w := by
    rw [F.mapDerivedCategoryFactors_hom_naturality_assoc,
      ← DerivedCategory.Q.map_comp, h, DerivedCategory.Q.map_comp]
  have hs :
      (hypercohomologyDerivedEquiv Y K₁ n (hypercohomologyMap Y v n α)).map F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map u₁)⟦n⟧' =
      (hypercohomologyDerivedEquiv Y K₀ n α).map F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app K₀ ≫ DerivedCategory.Q.map u₀)⟦n⟧' ≫
          (DerivedCategory.Q.map w)⟦n⟧' :=
    (congrArg (fun β : ShiftedHom
        (DerivedCategory.Q.obj (constantIntegerSheafComplexInt Y)) (DerivedCategory.Q.obj K₁) n =>
      β.map F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map u₁)⟦n⟧')
      (hypercohomologyDerivedEquiv_map Y v n α)).trans
      (shiftedHom_map_square F.mapDerivedCategory n (hypercohomologyDerivedEquiv Y K₀ n α)
        (DerivedCategory.Q.map v)
        (F.mapDerivedCategoryFactors.hom.app K₀ ≫ DerivedCategory.Q.map u₀)
        (F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map u₁)
        (DerivedCategory.Q.map w) (by simpa only [Category.assoc] using hd))
  let s := DerivedCategory.Q.map (inverseImageIntegerComplexIso f).inv ≫
    F.mapDerivedCategoryFactors.inv.app (constantIntegerSheafComplexInt Y)
  have hl := hypercohomologyInverseImagePullback_derived f u₁ n (hypercohomologyMap Y v n α)
  have hr := (hypercohomologyDerivedEquiv_map X w n
      (hypercohomologyInverseImagePullback f u₀ n α)).trans
    (congrArg (fun k => k ≫ (DerivedCategory.Q.map w)⟦n⟧')
      (hypercohomologyInverseImagePullback_derived f u₀ n α))
  have hsmain := congrArg (fun k => s ≫ k) hs
  dsimp only [s] at hsmain
  simp only [Category.assoc] at hl hr hsmain
  apply (hypercohomologyDerivedEquiv X L₁ n).injective
  exact hl.trans (hsmain.trans hr.symm)

end HodgeLean.Foundations.Motives
