module

public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkLocalSections
public import HodgeLean.Foundations.LefschetzOneOne.GagaOverSectionMap
public import HodgeLean.Foundations.LefschetzOneOne.GagaRestrictFrameCoordinates

@[expose] public section

/-! # Actual local splittings of epimorphisms onto rank-one framed modules -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M N : SheafOfModules.{u} R}

/-- A local section mapping to the specified frame generator gives the actual right inverse. -/
theorem overSectionHom_comp_frame (q : M ⟶ N) (U : Opens T)
    (e : N.over U ≅ SheafOfModules.unit (R.over U)) (s : M.val.obj (op U))
    (hs : localSheafFrameCoordinate e U le_rfl (q.val.app (op U) s) =
      (1 : R.obj.obj (op U))) :
    overSectionHom M U s ≫ q.over U ≫ e.hom = 𝟙 (SheafOfModules.unit (R.over U)) := by
  apply (SheafOfModules.unit (R.over U)).unitHomEquiv.injective
  apply Subtype.ext
  funext V
  change localSheafFrameCoordinate e V.unop.left (leOfHom V.unop.hom)
    (q.val.app (op V.unop.left)
      ((1 : R.obj.obj (op V.unop.left)) • M.val.presheaf.map V.unop.hom.op s)) =
        (1 : R.obj.obj (op V.unop.left))
  rw [one_smul]
  calc
    _ = localSheafFrameCoordinate e V.unop.left (leOfHom V.unop.hom)
        (N.val.presheaf.map V.unop.hom.op (q.val.app (op U) s)) :=
      congrArg (localSheafFrameCoordinate e V.unop.left (leOfHom V.unop.hom))
        (PresheafOfModules.naturality_apply q.val V.unop.hom.op s)
    _ = R.obj.map V.unop.hom.op (localSheafFrameCoordinate e U le_rfl (q.val.app (op U) s)) :=
      localSheafFrameCoordinate_restrict e U V.unop.left le_rfl (leOfHom V.unop.hom)
        (leOfHom V.unop.hom) _
    _ = 1 := by rw [hs]; exact (R.obj.map V.unop.hom.op).hom.map_one

/-- A surjective actual stalk map onto a framed rank-one target splits on a neighbourhood of that point. -/
theorem moduleSheaf_locally_split_of_stalk_surjective (q : M ⟶ N) (U : Opens T)
    (e : N.over U ≅ SheafOfModules.unit (R.over U)) (x : T) (hx : x ∈ U)
    (hq : Function.Surjective ((sheafModuleStalkFunctor R x).map q)) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧ ∃ s : N.over V ⟶ M.over V,
      s ≫ q.over V = 𝟙 (N.over V) := by
  let t := (localSheafFrameCoordinate e U le_rfl).symm (1 : R.obj.obj (op U))
  obtain ⟨V, hVU, hxV, m, hm⟩ := moduleSheaf_local_section_of_stalk_surjective q x hq U t hx
  let eV := restrictOverFrame e hVU
  have hm' : localSheafFrameCoordinate eV V le_rfl (q.val.app (op V) m) =
      (1 : R.obj.obj (op V)) := by
    rw [restrictOverFrame_coordinate, hm]
    calc
      _ = R.obj.map (homOfLE hVU).op (localSheafFrameCoordinate e U le_rfl t) :=
        localSheafFrameCoordinate_restrict e U V le_rfl hVU hVU t
      _ = 1 := by rw [LinearEquiv.apply_symm_apply]; exact (R.obj.map _).hom.map_one
  have hsec := overSectionHom_comp_frame q V eV m hm'
  refine ⟨V, hVU, hxV, eV.hom ≫ overSectionHom M V m, ?_⟩
  apply (cancel_mono eV.hom).1
  simp only [Category.assoc, hsec, Category.comp_id, Category.id_comp]


/-- Every epimorphism onto a framed rank-one target has an actual splitting near the given point. -/
theorem moduleSheaf_epi_locally_split_of_frame (q : M ⟶ N) [Epi q] (U : Opens T)
    (e : N.over U ≅ SheafOfModules.unit (R.over U)) (x : T) (hx : x ∈ U) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧ ∃ s : N.over V ⟶ M.over V,
      s ≫ q.over V = 𝟙 (N.over V) := by
  exact moduleSheaf_locally_split_of_stalk_surjective q U e x hx
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

#print axioms moduleSheaf_locally_split_of_stalk_surjective
#print axioms overSectionHom_comp_frame
#print axioms moduleSheaf_epi_locally_split_of_frame
end HodgeLean.Foundations.LefschetzOneOne
