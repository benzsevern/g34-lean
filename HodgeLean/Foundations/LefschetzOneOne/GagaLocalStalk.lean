module

public import HodgeLean.Foundations.LefschetzOneOne.GagaUnitStalk

@[expose] public section

/-! # Linear stalk maps from module coordinates on one neighbourhood -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : T.Presheaf RingCat.{u}}
variable {M N : PresheafOfModules.{u} R} {U : Opens T} {x : T}

/-- Local coordinates supply an additive cocone after intersecting each neighbourhood with U. -/
def localModuleStalkCocone (hx : x ∈ U)
    (f : ∀ V : Opens T, V ≤ U → M.obj (op V) →ₗ[R.obj (op V)] N.obj (op V))
    (hf : ∀ (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
      (m : M.obj (op V)), f W hW (M.presheaf.map (homOfLE hWV).op m) =
        N.presheaf.map (homOfLE hWV).op (f V hV m)) :
    Cocone ((OpenNhds.inclusion x).op ⋙ M.presheaf) where
  pt := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) N.presheaf x
  ι.app W := M.presheaf.map (homOfLE (inf_le_left : W.unop.1 ⊓ U ≤ W.unop.1)).op ≫
    AddCommGrpCat.ofHom (f (W.unop.1 ⊓ U) inf_le_right).toAddMonoidHom ≫
      TopCat.Presheaf.germ N.presheaf (W.unop.1 ⊓ U) x ⟨W.unop.2, hx⟩
  ι.naturality A B g := by
    ext m
    change TopCat.Presheaf.germ N.presheaf (B.unop.1 ⊓ U) x ⟨B.unop.2, hx⟩
      (f (B.unop.1 ⊓ U) inf_le_right
        (M.presheaf.map (homOfLE inf_le_left).op
          (M.presheaf.map ((OpenNhds.inclusion x).map g.unop).op m))) =
      TopCat.Presheaf.germ N.presheaf (A.unop.1 ⊓ U) x ⟨A.unop.2, hx⟩
        (f (A.unop.1 ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op m))
    let i : B.unop.1 ⊓ U ⟶ A.unop.1 ⊓ U :=
      homOfLE (inf_le_inf (leOfHom g.unop) le_rfl)
    have hrestr := hf (A.unop.1 ⊓ U) (B.unop.1 ⊓ U) inf_le_right inf_le_right
      (leOfHom i) (M.presheaf.map (homOfLE inf_le_left).op m)
    rw [← TopCat.Presheaf.germ_res_apply (X := T) N.presheaf i x ⟨B.unop.2, hx⟩]
    rw [← hrestr]
    congr 2
    have he : (M.presheaf.map (((OpenNhds.inclusion x).map g.unop).op ≫
        (homOfLE (inf_le_left : B.unop.1 ⊓ U ≤ B.unop.1)).op)) =
        M.presheaf.map ((homOfLE (inf_le_left : A.unop.1 ⊓ U ≤ A.unop.1)).op ≫ i.op) :=
      congrArg M.presheaf.map (Subsingleton.elim _ _)
    rw [Functor.map_comp, Functor.map_comp] at he
    exact congr($(he) m)

section LocalMap
variable (hx : x ∈ U)
    (f : ∀ V : Opens T, V ≤ U → M.obj (op V) →ₗ[R.obj (op V)] N.obj (op V))
    (hf : ∀ (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
      (m : M.obj (op V)), f W hW (M.presheaf.map (homOfLE hWV).op m) =
        N.presheaf.map (homOfLE hWV).op (f V hV m))

/-- The additive map on actual stalks induced by coordinates on one neighbourhood. -/
def localModuleStalkAddMap :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) M.presheaf x →+
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) N.presheaf x :=
  (colimit.desc _ (localModuleStalkCocone hx f hf)).hom

/-- On a subordinate open this map applies the given local coordinate to a section germ. -/
theorem localModuleStalkAddMap_germ (V : Opens T) (hV : V ≤ U) (hxV : x ∈ V)
    (m : M.obj (op V)) :
    localModuleStalkAddMap hx f hf (TopCat.Presheaf.germ M.presheaf V x hxV m) =
      TopCat.Presheaf.germ N.presheaf V x hxV (f V hV m) := by
  calc
    _ = (localModuleStalkCocone hx f hf).ι.app (op ⟨V, hxV⟩) m :=
      congr($(colimit.ι_desc (localModuleStalkCocone hx f hf) (op ⟨V, hxV⟩)) m)
    _ = _ := by
      change TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hx⟩
        (f (V ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op m)) = _
      rw [hf V (V ⊓ U) hV inf_le_right inf_le_left]
      exact TopCat.Presheaf.germ_res_apply (X := T) N.presheaf
        (homOfLE inf_le_left) x ⟨hxV, hx⟩ (f V hV m)

/-- The neighbourhood-coordinate map is linear over the actual stalk ring. -/
def localModuleStalkLinearMap :
    (moduleStalkFunctor R x).obj M →ₗ[R.stalk x] (moduleStalkFunctor R x).obj N where
  __ := localModuleStalkAddMap hx f hf
  map_smul' r m := by
    obtain ⟨V, hVU, hxV, r, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := RingCat.{u}) (X := T) R r hx
    obtain ⟨W, hWV, hxW, m, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.presheaf m hxV
    change M.obj (op W) at m
    change localModuleStalkAddMap hx f hf
      (R.germ V x hxV r • TopCat.Presheaf.germ M.presheaf W x hxW m) =
        R.germ V x hxV r • localModuleStalkAddMap hx f hf
          (TopCat.Presheaf.germ M.presheaf W x hxW m)
    rw [← R.germ_res_apply (homOfLE hWV) x hxW r]
    rw [← PresheafOfModules.germ_ringCat_smul]
    rw [localModuleStalkAddMap_germ hx f hf W (hWV.trans hVU) hxW]
    rw [(f W (hWV.trans hVU)).map_smul, PresheafOfModules.germ_ringCat_smul]
    rw [localModuleStalkAddMap_germ hx f hf W (hWV.trans hVU) hxW]

/-- Its linear form has the same section-germ formula. -/
theorem localModuleStalkLinearMap_germ (V : Opens T) (hV : V ≤ U) (hxV : x ∈ V)
    (m : M.obj (op V)) :
    localModuleStalkLinearMap hx f hf (TopCat.Presheaf.germ M.presheaf V x hxV m) =
      TopCat.Presheaf.germ N.presheaf V x hxV (f V hV m) :=
  localModuleStalkAddMap_germ hx f hf V hV hxV m

end LocalMap
/-- Inverse local coordinates commute with restriction when the coordinates do. -/
theorem localLinearEquiv_symm_restrict
    (e : ∀ V : Opens T, V ≤ U → M.obj (op V) ≃ₗ[R.obj (op V)] N.obj (op V))
    (he : ∀ (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
      (m : M.obj (op V)), e W hW (M.presheaf.map (homOfLE hWV).op m) =
        N.presheaf.map (homOfLE hWV).op (e V hV m))
    (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
    (n : N.obj (op V)) :
    (e W hW).symm (N.presheaf.map (homOfLE hWV).op n) =
      M.presheaf.map (homOfLE hWV).op ((e V hV).symm n) := by
  apply (e W hW).injective
  rw [LinearEquiv.apply_symm_apply, he V W hV hW hWV, LinearEquiv.apply_symm_apply]

/-- Compatible local linear coordinates give an equivalence of actual ambient stalks. -/
def localModuleStalkLinearEquiv (hx : x ∈ U)
    (e : ∀ V : Opens T, V ≤ U → M.obj (op V) ≃ₗ[R.obj (op V)] N.obj (op V))
    (he : ∀ (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
      (m : M.obj (op V)), e W hW (M.presheaf.map (homOfLE hWV).op m) =
        N.presheaf.map (homOfLE hWV).op (e V hV m)) :
    (moduleStalkFunctor R x).obj M ≃ₗ[R.stalk x] (moduleStalkFunctor R x).obj N where
  __ := localModuleStalkLinearMap hx (fun V hV ↦ (e V hV).toLinearMap) he
  invFun := localModuleStalkLinearMap hx (fun V hV ↦ (e V hV).symm.toLinearMap)
    (localLinearEquiv_symm_restrict e he)
  left_inv m := by
    obtain ⟨V, hVU, hxV, m, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.presheaf m hx
    change localModuleStalkLinearMap hx _ _
      (localModuleStalkLinearMap hx _ _ (TopCat.Presheaf.germ M.presheaf V x hxV m)) = _
    rw [localModuleStalkLinearMap_germ hx _ _ V hVU hxV]
    rw [localModuleStalkLinearMap_germ hx _ _ V hVU hxV]
    exact congrArg (TopCat.Presheaf.germ M.presheaf V x hxV)
      ((e V hVU).symm_apply_apply m)
  right_inv n := by
    obtain ⟨V, hVU, hxV, n, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := T) N.presheaf n hx
    change localModuleStalkLinearMap hx _ _
      (localModuleStalkLinearMap hx _ _ (TopCat.Presheaf.germ N.presheaf V x hxV n)) = _
    rw [localModuleStalkLinearMap_germ hx _ _ V hVU hxV]
    rw [localModuleStalkLinearMap_germ hx _ _ V hVU hxV]
    exact congrArg (TopCat.Presheaf.germ N.presheaf V x hxV)
      ((e V hVU).apply_symm_apply n)

#print axioms localModuleStalkLinearEquiv
#print axioms localLinearEquiv_symm_restrict
#print axioms localModuleStalkLinearMap
#print axioms localModuleStalkLinearMap_germ
#print axioms localModuleStalkAddMap
#print axioms localModuleStalkAddMap_germ
#print axioms localModuleStalkCocone
end HodgeLean.Foundations.LefschetzOneOne
