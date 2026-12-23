module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleMorphisms

@[expose] public section

/-! # Gluing actual module arrows from compatible local linear maps -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
variable {Y : Scheme} {M N : Y.Modules} {ι : Type}

namespace GagaLocalArrowGluing
end GagaLocalArrowGluing
open GagaLocalArrowGluing

theorem GagaLocalArrowGluing.arrow_gluing_res_res {P : Y.Modules} {U V W : Y.Opens}
    (hUV : U ≤ V) (hVW : V ≤ W) (s : Γ(P, W)) :
    P.presheaf.map (homOfLE hUV).op (P.presheaf.map (homOfLE hVW).op s) =
      P.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The chosen open cover also covers each actual section domain by its intersections. -/
theorem localArrow_cover (U : ι → Y.Opens) (hU : ∀ x : Y, ∃ i, x ∈ U i) (V : Y.Opens) :
    V ≤ ⨆ i, V ⊓ U i := by
  intro x hx
  obtain ⟨i, hi⟩ := hU x
  exact (le_iSup (fun i ↦ V ⊓ U i) i) ⟨hx, hi⟩

/-- Local linear maps define actual target sections on the intersections of a source section domain and the cover. -/
def localArrowSectionFamily (U : ι → Y.Opens)
    (a : ∀ i V, V ≤ U i → Γ(M, V) →ₗ[Γ(Y, V)] Γ(N, V))
    (V : Y.Opens) (s : Γ(M, V)) (i : ι) : Γ(N, V ⊓ U i) :=
  a i (V ⊓ U i) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s)

/-- Compatible local arrows give compatible actual target sections on every pairwise intersection. -/
theorem localArrowSectionFamily_compatible (U : ι → Y.Opens)
    (a : ∀ i V, V ≤ U i → Γ(M, V) →ₗ[Γ(Y, V)] Γ(N, V))
    (ha : ∀ i V W (hV : V ≤ U i) (hW : W ≤ U i) (hWV : W ≤ V) (s : Γ(M, V)),
      a i W hW (M.presheaf.map (homOfLE hWV).op s) =
        N.presheaf.map (homOfLE hWV).op (a i V hV s))
    (hab : ∀ i j V (hi : V ≤ U i) (hj : V ≤ U j) (s : Γ(M, V)),
      a i V hi s = a j V hj s)
    (V : Y.Opens) (s : Γ(M, V)) (i j : ι) :
    N.presheaf.map (homOfLE (inf_le_left : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ V ⊓ U i)).op
        (localArrowSectionFamily U a V s i) =
      N.presheaf.map (homOfLE inf_le_right).op (localArrowSectionFamily U a V s j) := by
  unfold localArrowSectionFamily
  rw [← ha i _ _ inf_le_right (inf_le_left.trans inf_le_right) inf_le_left,
    ← ha j _ _ inf_le_right (inf_le_right.trans inf_le_right) inf_le_right,
    arrow_gluing_res_res, arrow_gluing_res_res]
  exact hab i j _ _ _ _

/-- Restrictions to the specified actual cover detect equality of target sections. -/
theorem localArrow_section_ext (U : ι → Y.Opens) (hU : ∀ x : Y, ∃ i, x ∈ U i)
    (V : Y.Opens) (t u : Γ(N, V))
    (h : ∀ i, N.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op t =
      N.presheaf.map (homOfLE inf_le_left).op u) : t = u :=
  TopCat.Sheaf.eq_of_locally_eq' (F := ⟨N.presheaf, N.isSheaf⟩)
    (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left) (localArrow_cover U hU V) t u h

#print axioms localArrow_section_ext

section Gluing
variable (U : ι → Y.Opens) (hU : ∀ x : Y, ∃ i, x ∈ U i)
    (a : ∀ i V, V ≤ U i → Γ(M, V) →ₗ[Γ(Y, V)] Γ(N, V))
    (ha : ∀ i V W (hV : V ≤ U i) (hW : W ≤ U i) (hWV : W ≤ V) (s : Γ(M, V)),
      a i W hW (M.presheaf.map (homOfLE hWV).op s) =
        N.presheaf.map (homOfLE hWV).op (a i V hV s))
    (hab : ∀ i j V (hi : V ≤ U i) (hj : V ≤ U j) (s : Γ(M, V)),
      a i V hi s = a j V hj s)

include hU ha hab

/-- The prescribed local arrows have a unique actual glued target section for each source section. -/
theorem existsUnique_localArrowSection (V : Y.Opens) (s : Γ(M, V)) :
    ∃! t : Γ(N, V), ∀ i,
      N.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op t =
        localArrowSectionFamily U a V s i :=
  TopCat.Sheaf.existsUnique_gluing' (F := ⟨N.presheaf, N.isSheaf⟩)
    (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left) (localArrow_cover U hU V)
    (localArrowSectionFamily U a V s) (localArrowSectionFamily_compatible U a ha hab V s)

/-- The actual glued target section selected from the prescribed local arrow images. -/
def gluedLocalArrowSection (V : Y.Opens) (s : Γ(M, V)) : Γ(N, V) :=
  (existsUnique_localArrowSection U hU a ha hab V s).choose

/-- The glued section retains every specified local arrow image on its original intersection. -/
theorem gluedLocalArrowSection_restrict (V : Y.Opens) (s : Γ(M, V)) (i : ι) :
    N.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
      (gluedLocalArrowSection U hU a ha hab V s) = localArrowSectionFamily U a V s i :=
  (existsUnique_localArrowSection U hU a ha hab V s).choose_spec.1 i

/-- Gluing the actual local arrow images preserves addition of source sections. -/
theorem gluedLocalArrowSection_add (V : Y.Opens) (s t : Γ(M, V)) :
    gluedLocalArrowSection U hU a ha hab V (s + t) =
      gluedLocalArrowSection U hU a ha hab V s + gluedLocalArrowSection U hU a ha hab V t := by
  apply localArrow_section_ext U hU V
  intro i
  rw [gluedLocalArrowSection_restrict, map_add,
    gluedLocalArrowSection_restrict, gluedLocalArrowSection_restrict]
  simp only [localArrowSectionFamily, map_add]

/-- Gluing the actual local arrow images preserves the original section scalar action. -/
theorem gluedLocalArrowSection_smul (V : Y.Opens) (r : Γ(Y, V)) (s : Γ(M, V)) :
    gluedLocalArrowSection U hU a ha hab V (r • s) =
      r • gluedLocalArrowSection U hU a ha hab V s := by
  apply localArrow_section_ext U hU V
  intro i
  rw [gluedLocalArrowSection_restrict, Scheme.Modules.map_smul, gluedLocalArrowSection_restrict]
  simp only [localArrowSectionFamily, Scheme.Modules.map_smul, map_smul]

/-- Glued local arrow sections commute with the actual module restrictions. -/
theorem gluedLocalArrowSection_naturality (V W : Y.Opens) (hWV : W ≤ V) (s : Γ(M, V)) :
    N.presheaf.map (homOfLE hWV).op (gluedLocalArrowSection U hU a ha hab V s) =
      gluedLocalArrowSection U hU a ha hab W (M.presheaf.map (homOfLE hWV).op s) := by
  apply localArrow_section_ext U hU W
  intro i
  let k : W ⊓ U i ≤ V ⊓ U i := inf_le_inf hWV le_rfl
  calc
    _ = N.presheaf.map (homOfLE k).op
        (N.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
          (gluedLocalArrowSection U hU a ha hab V s)) := by
      rw [arrow_gluing_res_res, arrow_gluing_res_res]
    _ = N.presheaf.map (homOfLE k).op (localArrowSectionFamily U a V s i) := by
      rw [gluedLocalArrowSection_restrict]
    _ = a i (W ⊓ U i) inf_le_right
        (M.presheaf.map (homOfLE k).op
          (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op s)) :=
      (ha i (V ⊓ U i) (W ⊓ U i) inf_le_right inf_le_right k _).symm
    _ = localArrowSectionFamily U a W (M.presheaf.map (homOfLE hWV).op s) i := by
      unfold localArrowSectionFamily
      rw [arrow_gluing_res_res, arrow_gluing_res_res]
    _ = _ := (gluedLocalArrowSection_restrict U hU a ha hab W
      (M.presheaf.map (homOfLE hWV).op s) i).symm

/-- The actual section map obtained by gluing the prescribed local linear maps. -/
def gluedLocalArrowLinear (V : Y.Opens) : Γ(M, V) →ₗ[Γ(Y, V)] Γ(N, V) where
  toFun := gluedLocalArrowSection U hU a ha hab V
  map_add' := gluedLocalArrowSection_add U hU a ha hab V
  map_smul' := gluedLocalArrowSection_smul U hU a ha hab V

/-- Compatible actual local arrows assemble to an actual morphism of the original module sheaves. -/
def glueLocalArrow : M ⟶ N where
  val :=
    { app V := ModuleCat.ofHom (gluedLocalArrowLinear U hU a ha hab V.unop)
      naturality := by
        intro V W f
        ext s
        exact (gluedLocalArrowSection_naturality U hU a ha hab V.unop W.unop
          (leOfHom f.unop) s).symm }

/-- The actual global arrow retains the prescribed local map on every subordinate open. -/
theorem glueLocalArrow_app (i : ι) (V : Y.Opens) (hi : V ≤ U i) (s : Γ(M, V)) :
    (glueLocalArrow U hU a ha hab).val.app (op V) s = a i V hi s := by
  change gluedLocalArrowSection U hU a ha hab V s = _
  apply localArrow_section_ext U hU V
  intro j
  rw [gluedLocalArrowSection_restrict]
  change a j (V ⊓ U j) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) = _
  rw [← ha i V (V ⊓ U j) hi (inf_le_left.trans hi) inf_le_left]
  exact hab j i (V ⊓ U j) inf_le_right (inf_le_left.trans hi) _

/-- The prescribed local maps uniquely determine the actual global module arrow. -/
theorem glueLocalArrow_unique (f : M ⟶ N)
    (hf : ∀ i V (hi : V ≤ U i) (s : Γ(M, V)), f.val.app (op V) s = a i V hi s) :
    f = glueLocalArrow U hU a ha hab := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext s
  apply localArrow_section_ext U hU V.unop
  intro i
  change N.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op
      (f.val.app V s) =
    N.presheaf.map (homOfLE inf_le_left).op (gluedLocalArrowSection U hU a ha hab V.unop s)
  calc
    _ = f.val.app (op (V.unop ⊓ U i))
        (M.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op s) :=
      (PresheafOfModules.naturality_apply f.val (homOfLE inf_le_left).op s).symm
    _ = localArrowSectionFamily U a V.unop s i := hf i (V.unop ⊓ U i) inf_le_right _
    _ = _ := (gluedLocalArrowSection_restrict U hU a ha hab V.unop s i).symm

#print axioms glueLocalArrow_unique

#print axioms glueLocalArrow_app

#print axioms gluedLocalArrowLinear
#print axioms glueLocalArrow

#print axioms gluedLocalArrowSection_naturality

#print axioms gluedLocalArrowSection_smul

#print axioms gluedLocalArrowSection_add

#print axioms gluedLocalArrowSection
#print axioms gluedLocalArrowSection_restrict

#print axioms existsUnique_localArrowSection
end Gluing

#print axioms localArrow_cover
#print axioms localArrowSectionFamily
#print axioms localArrowSectionFamily_compatible
end HodgeLean.Foundations.LefschetzOneOne
