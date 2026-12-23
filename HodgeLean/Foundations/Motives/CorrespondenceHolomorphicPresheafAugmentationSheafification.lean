module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicPresheafAugmentation
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafificationIso
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

/-! # Sheafification recovers the actual holomorphic constant augmentation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Sheafifying the actual presheaf augmentation gives the original constant-to-holomorphic de Rham augmentation. -/
theorem constantsToHolomorphicDeRhamPresheafComplex_sheafification
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToHolomorphicDeRhamPresheafComplex X d) ≫
      (holomorphicDeRhamSheafificationIso X d).hom =
    (HomologicalComplex.singleMapHomologicalComplex
      (additiveSheafificationFunctor (TopCat.of (ComplexPoint X))) (.up ℕ) 0).hom.app
        (TopCat.Presheaf.const (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ)) ≫
      constantsToHolomorphicDeRhamComplex X d := by
  let Y := TopCat.of (ComplexPoint X)
  let A := TopCat.Presheaf.const Y (AddCommGrpCat.of ℂ)
  let e := HomologicalComplex.singleMapHomologicalComplex (additiveSheafificationFunctor Y) (.up ℕ) 0
  apply (cancel_epi (e.inv.app A)).mp
  simp only [← Category.assoc]
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change ((e.inv.app A).f 0 ≫ (additiveSheafificationFunctor Y).map
      ((constantsToHolomorphicDeRhamPresheafComplex X d).f 0)) ≫ 𝟙 _ =
    (constantsToHolomorphicDeRhamComplex X d).f 0
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp only [CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id,
    constantsToHolomorphicDeRhamPresheafComplex, constantsToHolomorphicDeRhamComplex,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  change (additiveSheafificationFunctor Y).map (𝟙 A) ≫
    (additiveSheafificationFunctor Y).map (constantsToHolomorphicDeRhamZero X d) = _
  rw [(additiveSheafificationFunctor Y).map_id A, Category.id_comp]
  rfl

end HodgeLean.Foundations.Motives
