module

public import Mathlib.Algebra.Category.ModuleCat.Stalk

@[expose] public section

/-! # Linear maps on the actual module stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : T.Presheaf RingCat.{u}}

/-- The underlying additive stalk map is linear for the actual stalk-ring actions. -/
def moduleStalkMap {M N : PresheafOfModules.{u} R} (f : M ⟶ N) (x : T) :
    ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) M.presheaf x) →ₗ[R.stalk x]
      ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) N.presheaf x) where
  __ := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
    ((PresheafOfModules.toPresheaf R).map f)).hom
  map_smul' r m := by
    let α : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) M.presheaf x) →+
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) N.presheaf x) :=
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((PresheafOfModules.toPresheaf R).map f)).hom
    change α (r • m) = r • α m
    have hmap (W : Opens T) (hxW : x ∈ W) (c : M.obj (Opposite.op W)) :
        α (TopCat.Presheaf.germ M.presheaf W x hxW c) =
          TopCat.Presheaf.germ N.presheaf W x hxW (f.app (Opposite.op W) c) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
        ((PresheafOfModules.toPresheaf R).map f) c
    obtain ⟨U, hxU, a, rfl⟩ := R.exists_germ_eq r
    obtain ⟨V, hVU, hxV, b, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.presheaf m hxU
    change M.obj (Opposite.op V) at b
    rw [← R.germ_res_apply (homOfLE hVU) x hxV a]
    rw [← PresheafOfModules.germ_ringCat_smul, hmap]
    rw [(f.app (Opposite.op V)).hom.map_smul,
      PresheafOfModules.germ_ringCat_smul, hmap]

/-- A linear stalk map sends a section germ to the germ of its actual image. -/
theorem moduleStalkMap_germ {M N : PresheafOfModules.{u} R} (f : M ⟶ N)
    (x : T) (U : Opens T) (hx : x ∈ U) (m : M.obj (Opposite.op U)) :
    moduleStalkMap f x (TopCat.Presheaf.germ M.presheaf U x hx m) =
      TopCat.Presheaf.germ N.presheaf U x hx (f.app (Opposite.op U) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf R).map f) m

/-- The actual stalk modules and linear stalk maps form a functor. -/
def moduleStalkFunctor (R : T.Presheaf RingCat.{u}) (x : T) :
    PresheafOfModules.{u} R ⥤ ModuleCat.{u} (R.stalk x) where
  obj M := ModuleCat.of (R.stalk x)
    ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) M.presheaf x)
  map f := ModuleCat.ofHom (moduleStalkMap f x)
  map_id M := by
    ext m
    obtain ⟨U, hx, m, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.presheaf m
    change moduleStalkMap (𝟙 M) x (TopCat.Presheaf.germ M.presheaf U x hx m) = _
    rw [moduleStalkMap_germ]
    rfl
  map_comp {M N P} f g := by
    ext m
    obtain ⟨U, hx, m, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.presheaf m
    change moduleStalkMap (f ≫ g) x (TopCat.Presheaf.germ M.presheaf U x hx m) =
      moduleStalkMap g x (moduleStalkMap f x (TopCat.Presheaf.germ M.presheaf U x hx m))
    rw [moduleStalkMap_germ, moduleStalkMap_germ, moduleStalkMap_germ]
    rfl

/-- Forgetting the stalk-ring action recovers the actual additive stalk functor. -/
def moduleStalkForgetIso (R : T.Presheaf RingCat.{u}) (x : T) :
    moduleStalkFunctor R x ⋙ forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u} ≅
      PresheafOfModules.toPresheaf.{u} R ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  NatIso.ofComponents (fun M ↦ Iso.refl _) (by
    intro M N f
    ext m
    rfl)

#print axioms moduleStalkMap
#print axioms moduleStalkMap_germ
#print axioms moduleStalkFunctor
#print axioms moduleStalkForgetIso
end HodgeLean.Foundations.LefschetzOneOne
