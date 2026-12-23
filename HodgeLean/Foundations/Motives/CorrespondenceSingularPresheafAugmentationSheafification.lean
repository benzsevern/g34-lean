module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafAugmentation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

/-! # Sheafification recovers the actual singular constant augmentation
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Sheafifying the actual presheaf augmentation gives the original constant-to-singular sheaf augmentation. -/
theorem constantsToSingularCochainPresheafComplex_sheafification (R : Type) [CommRing R]
    (Y : TopCat.{0}) :
    (additiveSheafificationComplexFunctor Y).map (constantsToSingularCochainPresheafComplex R Y) =
      (HomologicalComplex.singleMapHomologicalComplex (additiveSheafificationFunctor Y) (.up ℕ) 0).hom.app
        (TopCat.Presheaf.const Y (AddCommGrpCat.of R)) ≫
        AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex R Y := by
  let A := TopCat.Presheaf.const Y (AddCommGrpCat.of R)
  let e := HomologicalComplex.singleMapHomologicalComplex (additiveSheafificationFunctor Y) (.up ℕ) 0
  have he : e.inv.app A ≫ e.hom.app A = 𝟙 _ := (e.app A).inv_hom_id
  apply (cancel_epi (e.inv.app A)).mp
  rw [← Category.assoc, he, Category.id_comp]
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (e.inv.app A).f 0 ≫ (additiveSheafificationFunctor Y).map
      ((constantsToSingularCochainPresheafComplex R Y).f 0) =
    (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex R Y).f 0
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp only [CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
    Functor.map_id, Category.id_comp,
    constantsToSingularCochainPresheafComplex,
    AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  change (additiveSheafificationFunctor Y).map (𝟙 A) ≫
    (additiveSheafificationFunctor Y).map (AlgebraicTopology.Singular.constantsToSingularCochainZero R Y) = _
  rw [(additiveSheafificationFunctor Y).map_id A, Category.id_comp]
  rfl

end HodgeLean.Foundations.Motives
