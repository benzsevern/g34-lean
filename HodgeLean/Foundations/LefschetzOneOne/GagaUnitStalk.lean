module

public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafStalk

@[expose] public section

/-! # The scalar coordinate of the unit module stalk -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : T.Presheaf RingCat.{u}) (x : T)

/-- The additive stalk comparison for the actual unit presheaf. -/
def unitModuleStalkAddIso :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T)
      (PresheafOfModules.unit R).presheaf x ≅
        (forget₂ RingCat.{u} AddCommGrpCat.{u}).obj (R.stalk x) :=
  (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R)).symm

/-- A unit-section germ has exactly the corresponding scalar germ. -/
theorem unitModuleStalkAddIso_germ (U : Opens T) (hx : x ∈ U) (r : R.obj (Opposite.op U)) :
    (unitModuleStalkAddIso R x).hom
      (TopCat.Presheaf.germ (PresheafOfModules.unit R).presheaf U x hx r) =
        R.germ U x hx r := by
  exact congr($(ι_preservesColimitIso_inv
    (G := forget₂ RingCat.{u} AddCommGrpCat.{u})
    (F := (OpenNhds.inclusion x).op ⋙ R) (Opposite.op ⟨U, hx⟩)) r)

/-- The unit stalk comparison is linear for the actual stalk-ring action. -/
def unitModuleStalkLinearEquiv :
    (moduleStalkFunctor R x).obj (PresheafOfModules.unit R) ≃ₗ[R.stalk x] R.stalk x where
  __ := (unitModuleStalkAddIso R x).addCommGroupIsoToAddEquiv
  map_smul' r m := by
    obtain ⟨U, hxU, r, rfl⟩ := R.exists_germ_eq r
    obtain ⟨V, hVU, hxV, m, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := T)
        (PresheafOfModules.unit R).presheaf m hxU
    change R.obj (Opposite.op V) at m
    rw [← R.germ_res_apply (homOfLE hVU) x hxV r]
    rw [← PresheafOfModules.germ_ringCat_smul]
    change (unitModuleStalkAddIso R x).hom
      (TopCat.Presheaf.germ (PresheafOfModules.unit R).presheaf V x hxV
        (R.map (homOfLE hVU).op r * m)) = _
    rw [unitModuleStalkAddIso_germ]
    change R.germ V x hxV (_ * _) =
      R.germ V x hxV _ * (unitModuleStalkAddIso R x).hom
        (TopCat.Presheaf.germ (PresheafOfModules.unit R).presheaf V x hxV m)
    rw [unitModuleStalkAddIso_germ]
    exact (R.germ V x hxV).hom.map_mul _ _

/-- A specified sheaf frame gives the corresponding scalar-linear stalk coordinate. -/
def sheafFrameStalkLinearEquiv
    (S : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
    {M : SheafOfModules.{u} S} (e : M ≅ SheafOfModules.unit S) :
    (sheafModuleStalkFunctor S x).obj M ≃ₗ[
      TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) S.obj x]
        TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) S.obj x :=
  ((sheafModuleStalkFunctor S x).mapIso e).toLinearEquiv ≪≫ₗ
    unitModuleStalkLinearEquiv S.obj x

/-- Stalks carrying a specified frame are finitely generated over the scalar stalk. -/
theorem sheafFrameStalk_finite
    (S : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
    {M : SheafOfModules.{u} S} (e : M ≅ SheafOfModules.unit S) :
    Module.Finite (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) S.obj x)
      ((sheafModuleStalkFunctor S x).obj M) :=
  Module.Finite.equiv (sheafFrameStalkLinearEquiv x S e).symm

#print axioms sheafFrameStalkLinearEquiv
#print axioms sheafFrameStalk_finite
#print axioms unitModuleStalkLinearEquiv
#print axioms unitModuleStalkAddIso_germ
#print axioms unitModuleStalkAddIso
end HodgeLean.Foundations.LefschetzOneOne
