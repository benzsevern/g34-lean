module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalExtensionPullback

@[expose] public section

/-! # Naturality of the original singular global-cohomology regrading
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse regrading maps used by the original singular comparison commute with actual pullback. -/
theorem singularGlobalRegrade_inverse_naturality {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    (n : ℕ) (w : (AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ
      (TopCat.of (ComplexPoint Y))).homology n) :
    HomologicalComplex.homologyMap (globalSectionsSingularCochainComplexIntIsoExtendField ℚ X).inv (n : ℤ)
      (((AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) rfl).inv
        (HomologicalComplex.homologyMap (HodgeLean.Foundations.Program.singularGlobalSheafPullback
          (TopCat.ofHom (Point.continuousMap f))) n w)) =
    HomologicalComplex.homologyMap
      (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of (ComplexPoint Y))).mapHomologicalComplex
        (.up ℤ)).map (singularComplexIntPullback f)) (n : ℤ)
      (HomologicalComplex.homologyMap (globalSectionsSingularCochainComplexIntIsoExtendField ℚ Y).inv (n : ℤ)
        (((AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint Y))).extendHomologyIso
          ComplexShape.embeddingUpNat (j := n) rfl).inv w)) := by
  let k := HodgeLean.Foundations.Program.singularGlobalSheafPullback (TopCat.ofHom (Point.continuousMap f))
  let u := ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
    (TopCat.of (ComplexPoint Y))).mapHomologicalComplex (.up ℤ)).map (singularComplexIntPullback f)
  let iX := HomologicalComplex.homologyMapIso (globalSectionsSingularCochainComplexIntIsoExtendField ℚ X) (n : ℤ)
  let iY := HomologicalComplex.homologyMapIso (globalSectionsSingularCochainComplexIntIsoExtendField ℚ Y) (n : ℤ)
  let jX := (AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  let jY := (AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint Y))).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  have h0 := congrArg (fun m => HomologicalComplex.homologyMap m (n : ℤ)) (singularGlobalExtension_pullback f)
  simp only [HomologicalComplex.homologyMap_comp] at h0
  change HomologicalComplex.homologyMap u (n : ℤ) ≫ iX.hom = iY.hom ≫
    HomologicalComplex.homologyMap (HomologicalComplex.extendMap k ComplexShape.embeddingUpNat) (n : ℤ) at h0
  have hi : iY.inv ≫ HomologicalComplex.homologyMap u (n : ℤ) =
      HomologicalComplex.homologyMap (HomologicalComplex.extendMap k ComplexShape.embeddingUpNat) (n : ℤ) ≫ iX.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hj : jY.inv ≫ HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap k ComplexShape.embeddingUpNat) (n : ℤ) =
      HomologicalComplex.homologyMap k n ≫ jX.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc,
      ← HomologicalComplex.extendHomologyIso_hom_naturality k ComplexShape.embeddingUpNat (j := n) rfl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have he1 := ConcreteCategory.congr_hom hj w
  have he2 := ConcreteCategory.congr_hom hi (jY.inv w)
  simp only [ConcreteCategory.comp_apply] at he1 he2
  exact (congrArg (fun v => iX.inv v) he1.symm).trans he2.symm

end HodgeLean.Foundations.Motives
