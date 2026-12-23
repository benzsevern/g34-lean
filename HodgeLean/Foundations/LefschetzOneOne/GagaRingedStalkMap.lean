module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalStalk
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

@[expose] public section

/-! # Actual scalar and module stalk maps for a ringed continuous map -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T Z : TopCat.{u}} (g : T ⟶ Z)
    {R : Z.Presheaf RingCat.{u}} {S : T.Presheaf RingCat.{u}}
    (φ : R ⟶ (Opens.map g).op ⋙ S) (p : T)

/-- The actual ringed-space morphism induces the scalar map on stalks. -/
def ringedScalarStalkMap : R.stalk (g p) →+* S.stalk p :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{u} (g p)).map φ ≫
    TopCat.Presheaf.stalkPushforward RingCat.{u} g S p).hom

/-- Its value on a regular section is its image section on the inverse-image open. -/
theorem ringedScalarStalkMap_germ (U : Opens Z) (hp : g p ∈ U) (r : R.obj (op U)) :
    ringedScalarStalkMap g φ p (R.germ U (g p) hp r) =
      S.germ ((Opens.map g).obj U) p hp (φ.app (op U) r) := by
  change TopCat.Presheaf.stalkPushforward RingCat.{u} g S p
    ((TopCat.Presheaf.stalkFunctor RingCat.{u} (g p)).map φ (R.germ U (g p) hp r)) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact congr($(TopCat.Presheaf.stalkPushforward_germ RingCat.{u} g S U p hp)
    (φ.app (op U) r))

variable {M : PresheafOfModules.{u} R} {N : PresheafOfModules.{u} S}

/-- A module map to actual pushforward induces an additive map on the corresponding stalks. -/
def ringedModuleStalkAddMap (h : M ⟶ (PresheafOfModules.pushforward φ).obj N) :
    (moduleStalkFunctor R (g p)).obj M →+ (moduleStalkFunctor S p).obj N :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (g p)).map
    ((PresheafOfModules.toPresheaf R).map h) ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} g N.presheaf p).hom

/-- The module stalk map applies the actual section map on the inverse-image open. -/
theorem ringedModuleStalkAddMap_germ
    (h : M ⟶ (PresheafOfModules.pushforward φ).obj N)
    (U : Opens Z) (hp : g p ∈ U) (m : M.obj (op U)) :
    ringedModuleStalkAddMap g φ p h (TopCat.Presheaf.germ M.presheaf U (g p) hp m) =
      TopCat.Presheaf.germ N.presheaf ((Opens.map g).obj U) p hp (h.app (op U) m) := by
  change TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} g N.presheaf p
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (g p)).map
      ((PresheafOfModules.toPresheaf R).map h)
        (TopCat.Presheaf.germ M.presheaf U (g p) hp m)) = _
  have hm := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) (X := Z)
    U (g p) hp ((PresheafOfModules.toPresheaf R).map h) m
  exact (congrArg (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} g N.presheaf p) hm).trans
    (congr($(TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} g N.presheaf U p hp)
      (h.app (op U) m)))

/-- The actual module stalk map is semilinear over the actual scalar stalk map. -/
def ringedModuleStalkMap (h : M ⟶ (PresheafOfModules.pushforward φ).obj N) :
    (moduleStalkFunctor R (g p)).obj M →ₛₗ[ringedScalarStalkMap g φ p]
      (moduleStalkFunctor S p).obj N where
  __ := ringedModuleStalkAddMap g φ p h
  map_smul' r m := by
    obtain ⟨U, hpU, r, rfl⟩ := R.exists_germ_eq r
    obtain ⟨V, hVU, hpV, m, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := Z)
        M.presheaf m hpU
    change M.obj (op V) at m
    change ringedModuleStalkAddMap g φ p h
      (R.germ U (g p) hpU r • TopCat.Presheaf.germ M.presheaf V (g p) hpV m) =
      ringedScalarStalkMap g φ p (R.germ U (g p) hpU r) •
        ringedModuleStalkAddMap g φ p h (TopCat.Presheaf.germ M.presheaf V (g p) hpV m)
    rw [← R.germ_res_apply (homOfLE hVU) (g p) hpV r]
    rw [← PresheafOfModules.germ_ringCat_smul]
    rw [ringedModuleStalkAddMap_germ g φ p h]
    have hh : h.app (op V) (R.map (homOfLE hVU).op r • m) =
        φ.app (op V) (R.map (homOfLE hVU).op r) •
          (show N.obj (op ((Opens.map g).obj V)) from h.app (op V) m) :=
      (h.app (op V)).hom.map_smul _ _
    rw [hh, PresheafOfModules.germ_ringCat_smul]
    rw [ringedScalarStalkMap_germ g φ p, ringedModuleStalkAddMap_germ g φ p h]

/-- Commuting actual module squares induce commuting stalk squares. -/
theorem ringedModuleStalkMap_naturality
    {M' : PresheafOfModules.{u} R} {N' : PresheafOfModules.{u} S}
    (h : M ⟶ (PresheafOfModules.pushforward φ).obj N)
    (h' : M' ⟶ (PresheafOfModules.pushforward φ).obj N')
    (a : M ⟶ M') (b : N ⟶ N')
    (hab : a ≫ h' = h ≫ (PresheafOfModules.pushforward φ).map b)
    (m : (moduleStalkFunctor R (g p)).obj M) :
    moduleStalkMap b p (ringedModuleStalkMap g φ p h m) =
      ringedModuleStalkMap g φ p h' (moduleStalkMap a (g p) m) := by
  obtain ⟨U, hp, m, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := Z) M.presheaf m
  change moduleStalkMap b p
    (ringedModuleStalkAddMap g φ p h (TopCat.Presheaf.germ M.presheaf U (g p) hp m)) =
    ringedModuleStalkAddMap g φ p h'
      (moduleStalkMap a (g p) (TopCat.Presheaf.germ M.presheaf U (g p) hp m))
  rw [ringedModuleStalkAddMap_germ, moduleStalkMap_germ, moduleStalkMap_germ,
    ringedModuleStalkAddMap_germ]
  have he := congrArg (fun k : M ⟶ (PresheafOfModules.pushforward φ).obj N' ↦
    k.app (op U) m) hab
  exact congrArg (TopCat.Presheaf.germ N'.presheaf ((Opens.map g).obj U) p hp) he.symm

#print axioms ringedModuleStalkMap_naturality
#print axioms ringedModuleStalkMap
#print axioms ringedModuleStalkAddMap
#print axioms ringedModuleStalkAddMap_germ
#print axioms ringedScalarStalkMap
#print axioms ringedScalarStalkMap_germ
end HodgeLean.Foundations.LefschetzOneOne
