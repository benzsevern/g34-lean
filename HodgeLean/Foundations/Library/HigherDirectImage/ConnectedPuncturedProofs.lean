module
-- shake: keep-all

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.HigherDirectImageStalk
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.UnitInterval

/-! Proofs for `ConnectedPunctured.lean`. -/

public section

noncomputable section

universe u

open CategoryTheory Opposite Topology TopologicalSpace

namespace HodgeLean.Foundations.Library.HigherDirectImage.ConnectedPuncturedProofs

/-- Under `hloc`, every neighbourhood of a point meets `O`. -/
theorem exists_mem_inter_of_hloc {X : Type*} [TopologicalSpace X] {O : Set X}
    (hloc : ∀ x : X, (𝓝 x).HasBasis (fun W : Set X ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ O)) id)
    {x : X} {N : Set X} (hN : N ∈ 𝓝 x) : ∃ z ∈ N, z ∈ O := by
  obtain ⟨W, ⟨_, hWc⟩, hWN⟩ := (hloc x).mem_iff.mp hN
  obtain ⟨z, hzW, hzO⟩ := hWc.nonempty
  exact ⟨z, hWN hzW, hzO⟩

open Weil.ConstantSheafSections in
/-- A section of the constant sheaf restricts to a constant section on some open neighbourhood
of each point of its domain. -/
theorem constSheaf_exists_local_const {X : TopCat.{u}} (M : AddCommGrpCat.{u}) {U : Opens X}
    {x : X} (hx : x ∈ U) (s : (constSheaf (X := X) M).presheaf.obj (op U)) :
    ∃ (N : Opens X) (_ : x ∈ N) (hNU : N ≤ U) (a : M),
      (constSheaf (X := X) M).presheaf.map (homOfLE hNU).op s = constSection M N a := by
  obtain ⟨a, ha⟩ := exists_germ_eq_germ_constSection M hx s
  obtain ⟨W, hxW, iU, iV, e⟩ := (constSheaf (X := X) M).presheaf.germ_eq x hx hx s
    (constSection M U a) ha
  refine ⟨W, hxW, iU.le, a, ?_⟩
  have h1 : homOfLE iU.le = iU := Subsingleton.elim _ _
  have h2 : iV = homOfLE iV.le := Subsingleton.elim _ _
  rw [h1, e, h2, constSection_res]

open Weil.ConstantSheafSections in
/-- If a section restricts to the constant section `a` near `z` and its germ at `z` is that of
the constant section `b`, then `a = b`. -/
theorem constSheaf_value_eq_of_germ {X : TopCat.{u}} (M : AddCommGrpCat.{u}) {U N : Opens X}
    {z : X} (hzU : z ∈ U) (hzN : z ∈ N) (hNU : N ≤ U)
    (s : (constSheaf (X := X) M).presheaf.obj (op U)) {a b : M}
    (hs : (constSheaf (X := X) M).presheaf.map (homOfLE hNU).op s = constSection M N a)
    (hb : (constSheaf (X := X) M).presheaf.germ U z hzU s =
      (constSheaf (X := X) M).presheaf.germ U z hzU (constSection M U b)) : a = b := by
  have h : (constSheaf (X := X) M).presheaf.germ U z hzU s =
      (constSheaf (X := X) M).presheaf.germ N z hzN (constSection M N a) := by
    rw [← hs, TopCat.Presheaf.germ_res_apply]
  exact eq_of_germ_constSection_eq M hzN hzU (h.symm.trans hb)

open Weil.ConstantSheafSections in
/-- Body of `constantSheaf_restrict_bijective_of_connected_punctured`. -/
theorem constantSheaf_restrict_bijective_of_connected_punctured_aux {X : TopCat.{u}}
    (O : Opens X)
    (hloc : ∀ x : X, (𝓝 x).HasBasis (fun W : Set X ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ (O : Set X))) id)
    (M : AddCommGrpCat.{u}) (U : Opens X) :
    Function.Bijective
      ((TopCat.Sheaf.presheaf
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M)).map
        (homOfLE (inf_le_left : U ⊓ O ≤ U)).op) := by
  classical
  change Function.Bijective
    ((constSheaf (X := X) M).presheaf.map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op)
  refine ⟨fun s₁ s₂ h ↦ ?_, fun t ↦ ?_⟩
  · refine TopCat.Presheaf.section_ext (constSheaf (X := X) M) U _ _ fun x hx ↦ ?_
    obtain ⟨N₁, hx₁, hN₁, a, ha⟩ := constSheaf_exists_local_const M hx s₁
    obtain ⟨N₂, hx₂, hN₂, b, hb⟩ := constSheaf_exists_local_const M hx s₂
    obtain ⟨z, hz, hzO⟩ := exists_mem_inter_of_hloc hloc
      ((N₁ ⊓ N₂).isOpen.mem_nhds (Opens.mem_inf.mpr ⟨hx₁, hx₂⟩))
    have hz₁ : z ∈ N₁ := (Opens.mem_inf.mp hz).1
    have hz₂ : z ∈ N₂ := (Opens.mem_inf.mp hz).2
    have hzU : z ∈ U := hN₁ hz₁
    have hg : (constSheaf (X := X) M).presheaf.germ U z hzU s₁ =
        (constSheaf (X := X) M).presheaf.germ U z hzU s₂ := by
      have := congrArg ((constSheaf (X := X) M).presheaf.germ (U ⊓ O) z
        (Opens.mem_inf.mpr ⟨hzU, hzO⟩)) h
      rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at this
    have hga : (constSheaf (X := X) M).presheaf.germ U z hzU s₁ =
        (constSheaf (X := X) M).presheaf.germ N₁ z hz₁ (constSection M N₁ a) := by
      rw [← ha, TopCat.Presheaf.germ_res_apply]
    have hgb : (constSheaf (X := X) M).presheaf.germ U z hzU s₂ =
        (constSheaf (X := X) M).presheaf.germ N₂ z hz₂ (constSection M N₂ b) := by
      rw [← hb, TopCat.Presheaf.germ_res_apply]
    have hab : a = b := eq_of_germ_constSection_eq M hz₁ hz₂ (hga.symm.trans (hg.trans hgb))
    subst hab
    have hxa : (constSheaf (X := X) M).presheaf.germ U x hx s₁ =
        (constSheaf (X := X) M).presheaf.germ N₁ x hx₁ (constSection M N₁ a) := by
      rw [← ha, TopCat.Presheaf.germ_res_apply]
    have hxb : (constSheaf (X := X) M).presheaf.germ U x hx s₂ =
        (constSheaf (X := X) M).presheaf.germ N₂ x hx₂ (constSection M N₂ a) := by
      rw [← hb, TopCat.Presheaf.germ_res_apply]
    rw [hxa, hxb, germ_constSection M N₁, germ_constSection M N₂]
  · -- the value function of `t` on `U ∩ O`
    have hval : ∀ z : X, ∃ a : M, ∀ hz : z ∈ U ⊓ O,
        (constSheaf (X := X) M).presheaf.germ (U ⊓ O) z hz t =
          (constSheaf (X := X) M).presheaf.germ (U ⊓ O) z hz (constSection M (U ⊓ O) a) := by
      intro z
      by_cases hz : z ∈ U ⊓ O
      · obtain ⟨a, ha⟩ := exists_germ_eq_germ_constSection M hz t
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨0, fun h ↦ absurd h hz⟩
    choose v hv using hval
    have hvloc : ∀ z (hz : z ∈ U ⊓ O), ∀ᶠ w in 𝓝 z, v w = v z := by
      intro z hz
      obtain ⟨N, hzN, hNU, a, ha⟩ := constSheaf_exists_local_const M hz t
      have haz : a = v z := constSheaf_value_eq_of_germ M hz hzN hNU t ha (hv z hz)
      filter_upwards [N.isOpen.mem_nhds hzN] with w hw
      rw [← constSheaf_value_eq_of_germ M (hNU hw) hw hNU t ha (hv w (hNU hw)), haz]
    letI : TopologicalSpace (M : Type u) := ⊥
    haveI : DiscreteTopology (M : Type u) := ⟨rfl⟩
    have hvconst : ∀ S : Set X, IsPreconnected S → (∀ w ∈ S, w ∈ U ⊓ O) →
        ∀ w₁ ∈ S, ∀ w₂ ∈ S, v w₁ = v w₂ := by
      intro S hS hSU w₁ hw₁ w₂ hw₂
      refine hS.constant (fun w hw ↦ ?_) hw₁ hw₂
      exact ((continuousAt_const (y := v w)).congr
        ((hvloc w (hSU w hw)).mono fun _ h ↦ h.symm)).continuousWithinAt
    -- connected punctured neighbourhoods inside `U`
    have hW : ∀ x : U, ∃ W : Set X, (W ∈ 𝓝 x.1 ∧ IsConnected (W ∩ (O : Set X))) ∧
        W ⊆ (U : Set X) :=
      fun x ↦ (hloc x.1).mem_iff.mp (U.isOpen.mem_nhds x.2)
    choose W hW using hW
    let N : U → Opens X := fun x ↦ ⟨interior (W x), isOpen_interior⟩
    have hxN : ∀ x : U, x.1 ∈ N x := fun x ↦ mem_interior_iff_mem_nhds.mpr (hW x).1.1
    have hNU : ∀ x : U, N x ≤ U := fun x z hz ↦ (hW x).2 (interior_subset hz)
    let c : U → M := fun x ↦ v (hW x).1.2.nonempty.some
    have hc : ∀ x : U, ∀ w ∈ W x ∩ (O : Set X), v w = c x := fun x w hw ↦
      hvconst _ (hW x).1.2.isPreconnected
        (fun y hy ↦ Opens.mem_inf.mpr ⟨(hW x).2 hy.1, hy.2⟩) w hw _
        (hW x).1.2.nonempty.some_mem
    have hcc : ∀ x y : U, ∀ z, z ∈ N x → z ∈ N y → c x = c y := by
      intro x y z hzx hzy
      obtain ⟨w, hw, hwO⟩ := exists_mem_inter_of_hloc hloc
        ((N x ⊓ N y).isOpen.mem_nhds (Opens.mem_inf.mpr ⟨hzx, hzy⟩))
      rw [← hc x w ⟨interior_subset (Opens.mem_inf.mp hw).1, hwO⟩,
        ← hc y w ⟨interior_subset (Opens.mem_inf.mp hw).2, hwO⟩]
    have hcompat : TopCat.Presheaf.IsCompatible (constSheaf (X := X) M).presheaf N
        (fun x ↦ constSection M (N x) (c x)) := by
      intro x y
      have e1 := constSection_res M (inf_le_left : N x ⊓ N y ≤ N x) (c x)
      have e2 := constSection_res M (inf_le_right : N x ⊓ N y ≤ N y) (c y)
      have e3 : constSection M (N x ⊓ N y) (c x) = constSection M (N x ⊓ N y) (c y) :=
        TopCat.Presheaf.section_ext (constSheaf (X := X) M) _ _ _ fun z hz ↦ by
          rw [hcc x y z (Opens.mem_inf.mp hz).1 (Opens.mem_inf.mp hz).2]
      exact e1.trans (e3.trans e2.symm)
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (constSheaf (X := X) M) N U
      (fun x ↦ homOfLE (hNU x))
      (fun z hz ↦ Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hxN ⟨z, hz⟩⟩)
      (fun x ↦ constSection M (N x) (c x)) hcompat
    refine ⟨s, TopCat.Presheaf.section_ext (constSheaf (X := X) M) (U ⊓ O) _ _ fun z hz ↦ ?_⟩
    have hzU : z ∈ U := (Opens.mem_inf.mp hz).1
    have hzO : z ∈ O := (Opens.mem_inf.mp hz).2
    rw [TopCat.Presheaf.germ_res_apply, hv z hz]
    have h1 : (constSheaf (X := X) M).presheaf.germ U z hzU s =
        (constSheaf (X := X) M).presheaf.germ (N ⟨z, hzU⟩) z (hxN ⟨z, hzU⟩)
          (constSection M (N ⟨z, hzU⟩) (c ⟨z, hzU⟩)) := by
      rw [← hs ⟨z, hzU⟩, TopCat.Presheaf.germ_res_apply]
    rw [h1, germ_constSection M (N ⟨z, hzU⟩), germ_constSection M (U ⊓ O),
      hc ⟨z, hzU⟩ z ⟨interior_subset (hxN ⟨z, hzU⟩), hzO⟩]

/-- Body of `isIso_unit_of_restrict_bijective`. -/
theorem isIso_unit_of_restrict_bijective_aux {Y : TopCat.{u}} (V : Opens Y)
    (G : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (hG : ∀ U : Opens Y,
      Function.Bijective ((TopCat.Sheaf.presheaf G).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion').unit.app
      G) := by
  have hj : IsOpenEmbedding V.inclusion' := V.isOpenEmbedding
  haveI := hj.functor_isContinuous
  -- the naive adjunction `W ↦ G(j '' W) ⊣ j_*`, whose unit is restriction
  have hbij : ∀ (U W : Opens Y) (f : op U ⟶ op W), W = U ⊓ V →
      Function.Bijective ((TopCat.Sheaf.presheaf G).map f) := by
    intro U W f hW
    subst hW
    have hf : f = (homOfLE (inf_le_left : U ⊓ V ≤ U)).op := Subsingleton.elim _ _
    subst hf
    exact hG U
  have h2 : IsIso ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
      (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
      (Opens.grothendieckTopology Y)).unit.app G) := by
    suffices IsIso ((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map
        ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
          (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
          (Opens.grothendieckTopology Y)).unit.app G)) from
      isIso_of_reflects_iso _ (sheafToPresheaf _ _)
    have hc : ∀ U : (Opens Y)ᵒᵖ, IsIso
        (((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map
          ((hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
            (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
            (Opens.grothendieckTopology Y)).unit.app G)).app U) := by
      intro U
      obtain ⟨U⟩ := U
      change IsIso (((hj.isOpenMap.adjunction.op.whiskerLeft _).unit.app G.obj).app (op U))
      rw [Adjunction.whiskerLeft_unit_app_app]
      exact (ConcreteCategory.isIso_iff_bijective _).mpr
        (hbij U _ _ (Opens.functor_map_eq_inf V U))
    exact NatIso.isIso_of_isIso_app _
  have key := Adjunction.unit_leftAdjointUniq_hom_app
    (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
      (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion') G
  have h3 := Iso.isIso_hom ((Adjunction.leftAdjointUniq
    (hj.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
      (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y))
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion')).app G)
  rw [← key]
  exact IsIso.comp_isIso' h2 (Functor.map_isIso _ _)

/-- Body of `pushforward_iso_extension_of_connected_punctured`: the two steps above, with
`O = p⁻¹ V` and `G = p_* F`; the restriction maps of `p_* F` are those of `F` over preimages. -/
theorem pushforward_iso_extension_of_connected_punctured_aux {X Y : TopCat.{u}} (p : X ⟶ Y)
    (V : Opens Y)
    (hloc : ∀ x : X, (𝓝 x).HasBasis (fun W : Set X ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ p ⁻¹' V)) id)
    (M : AddCommGrpCat.{u}) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion').unit.app
      ((Stacks.Topology.pushforwardSheafFunctor p).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M))) :=
  isIso_unit_of_restrict_bijective_aux V _ fun U ↦
    constantSheaf_restrict_bijective_of_connected_punctured_aux ((Opens.map p).obj V) hloc M
      ((Opens.map p).obj U)

end HodgeLean.Foundations.Library.HigherDirectImage.ConnectedPuncturedProofs
