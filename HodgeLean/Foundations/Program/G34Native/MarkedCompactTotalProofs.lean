module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalDefs

import all HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescentDefs
import HodgeLean.Foundations.Program.HurwitzPrymCovSphere
import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected

public section

noncomputable section

open Filter Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseCentredChart MarkedMovingDiscFill
open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (radius powered_positions_separated)

namespace MarkedCompactTotalProofs

/-- The normalized filled power followed by radial transport computes the quotient coordinates.
Source: `Patch.over_base`, the moving disc pullback, and `b65x_round_centre`. -/
theorem baseMap_patchMap (a : Patch) (x : pathComponent a.parameter × PowerDisc.Disc) :
    baseMap (patchMap a x) =
      (x.1.val.val, centredSphereMove a.centre x.1.val
        ((position a.centre a.label + (radius a.centre : ℂ) * x.2.val ^ 2 : ℂ) : OnePoint ℂ)) := by
  by_cases hz : x.2.val = 0
  · have htrack := b65x_round_centre (position a.centre)
      (fun j ↦ position x.1.val.val j - position a.centre j)
      (powered_positions_separated a.centre).1 x.1.val.property
      (powered_positions_separated a.centre).2 a.label
    rw [add_sub_cancel] at htrack
    have hbranch : centredSphereMove a.centre x.1.val (position a.centre a.label : OnePoint ℂ) =
        (position x.1.val.val a.label : OnePoint ℂ) := congrArg OnePoint.some htrack
    have hoffset :
        position a.centre a.label + (radius a.centre : ℂ) * x.2.val ^ 2 =
          position a.centre a.label := by
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    rw [hoffset, hbranch]
    have hlabel : pointLabel (.inr ⟨a, x⟩) =
        .inr (x.1.val.val, a.label, verticalGerm a x.1) := by
      simp only [pointLabel, dif_pos hz]
    unfold patchMap baseMap attach
    rw [Quotient.lift_mk, Function.comp_apply, hlabel]
  · let z : pathComponent a.parameter × PowerDisc.Punctured :=
      (x.1, ⟨x.2.val, hz, x.2.property⟩)
    have hproj := (a.comparison z).val.property
    change MarkedFullBaseGlobalSheet.projection (seam a z) =
      movingDiscChart a.centre (powered_positions_separated a.centre).1
        (powered_positions_separated a.centre).2 a.parameter a.label
        (discSheetProjection a.sheet (a.comparison z)) at hproj
    rw [a.over_base z] at hproj
    have hattach : patchMap a x = attach (.inl (seam a z)) :=
      Quotient.sound (show pointLabel _ = pointLabel _ by simp only [pointLabel, dif_neg hz]; rfl)
    rw [hattach]
    exact congrArg Subtype.val hproj

end MarkedCompactTotalProofs

private theorem centredParameters_open (c : boundary_punctured 17) (R : ℝ) :
    IsOpen {b : boundary_punctured 17 | ∀ j : Fin 20, ‖position b j - position c j‖ < R} := by
  have hpower : Continuous (fun b : boundary_punctured 17 ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).pow _
  have hopen (j : Fin 20) : IsOpen {b : boundary_punctured 17 |
      ‖position b j - position c j‖ < R} :=
    isOpen_lt (((MarkedPlumbingAtlasDefs.plumbingPosition_continuous j.val
      (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower).sub
      continuous_const).norm continuous_const
  convert isOpen_iInter_of_finite hopen using 1
  ext b
  simp only [Set.mem_iInter, Set.mem_setOf_eq]

private theorem centred_base_homeomorph (a : Patch) :
    ∃ E : (CentredParameters a.centre (radius a.centre) × OnePoint ℂ) ≃ₜ
        (CentredParameters a.centre (radius a.centre) × OnePoint ℂ),
      ∀ b z, E (b, z) = (b, centredSphereMove a.centre b z) := by
  let c := a.centre
  let R := radius c
  have hR : 0 < R := (powered_positions_separated c).1
  have hparam : Continuous (fun b : CentredParameters c R ↦ b.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hpower : Continuous (fun b : CentredParameters c R ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦ (continuous_const.mul ((continuous_apply k).comp hparam)).pow _
  have hdisplacement : Continuous (fun b : CentredParameters c R ↦
      fun j ↦ position b.val j - position c j) :=
    continuous_pi fun j ↦ ((MarkedPlumbingAtlasDefs.plumbingPosition_continuous
      j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower).sub continuous_const
  have hc : Continuous (fun p : CentredParameters c R × OnePoint ℂ ↦
      centredSphereMove c p.1 p.2) := by
    unfold centredSphereMove b65x_round
    exact MarkedFullBaseCentredChart.sphere_pushes_continuous
      (B := CentredParameters c R) (n := 20) (position c) (fun b j ↦ position b.val j - position c j) hdisplacement R hR
      (List.finRange 20)
  refine MarkedFullBaseCentredChart.fibre_homeomorph
    (B := CentredParameters c R) (X := OnePoint ℂ) (centredSphereMove c (R := R)) hc ?_
  intro b
  exact b65x_map_bijective (b65x_pushList_bijective (position c)
    (fun j ↦ position b.val j - position c j) hR b.property (List.finRange 20))

private def filledBaseChart (a : Patch) (z : pathComponent a.parameter × PowerDisc.Disc) :
    boundary_punctured 17 × OnePoint ℂ :=
  (z.1.val.val, centredSphereMove a.centre z.1.val
    ((position a.centre a.label + (radius a.centre : ℂ) * z.2.val : ℂ) : OnePoint ℂ))

private theorem filled_baseChart_openEmbedding (a : Patch) :
    IsOpenEmbedding (filledBaseChart a) := by
  letI : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  have hw := centredParameters_open a.centre (radius a.centre)
  letI : LocallyPathConnectedSpace (CentredParameters a.centre (radius a.centre)) :=
    hw.locallyPathConnectedSpace
  have hp := (IsOpen.pathComponent a.parameter).isOpenEmbedding_subtypeVal
  have hd : IsOpen ({z : ℂ | ‖z‖ < 1} : Set ℂ) :=
    isOpen_lt continuous_norm continuous_const
  have hr : (radius a.centre : ℂ) ≠ 0 := by
    exact_mod_cast (powered_positions_separated a.centre).1.ne'
  let D := (Homeomorph.mulLeft₀ (radius a.centre : ℂ) hr).trans
    (Homeomorph.addLeft (position a.centre a.label))
  have hf := OnePoint.isOpenEmbedding_coe.comp
    (D.isOpenEmbedding.comp hd.isOpenEmbedding_subtypeVal)
  obtain ⟨E, hE⟩ := centred_base_homeomorph a
  let includeParameter : CentredParameters a.centre (radius a.centre) × OnePoint ℂ →
      boundary_punctured 17 × OnePoint ℂ := Prod.map Subtype.val id
  have hinclude : IsOpenEmbedding includeParameter :=
    hw.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have heq : includeParameter ∘ E ∘
      Prod.map Subtype.val (fun z : PowerDisc.Disc ↦ ((D z.val : ℂ) : OnePoint ℂ)) =
      filledBaseChart a := by
    funext z
    change includeParameter (E (z.1.val, ((D z.2.val : ℂ) : OnePoint ℂ))) = _
    rw [hE]
    rfl
  rw [← heq]
  exact hinclude.comp (E.isOpenEmbedding.comp (hp.prodMap hf))

private theorem puncturedDisc_openEmbedding :
    IsOpenEmbedding (fun z : PowerDisc.Punctured ↦ (⟨z.val, z.property.2⟩ : PowerDisc.Disc)) := by
  let U : Set PowerDisc.Disc := {z | z.val ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_subtype_val continuous_const
  let e : PowerDisc.Punctured ≃ₜ U :=
    { toFun := fun z ↦ ⟨⟨z.val, z.property.2⟩, z.property.1⟩
      invFun := fun z ↦ ⟨z.val.val, z.property, z.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private theorem movingDiscChart_openEmbedding (a : Patch) :
    IsOpenEmbedding (movingDiscChart a.centre (powered_positions_separated a.centre).1
      (powered_positions_separated a.centre).2 a.parameter a.label) := by
  let f := movingDiscChart a.centre (powered_positions_separated a.centre).1
    (powered_positions_separated a.centre).2 a.parameter a.label
  have h : IsOpenEmbedding (Subtype.val ∘ f) :=
    (filled_baseChart_openEmbedding a).comp
      (IsOpenEmbedding.id.prodMap puncturedDisc_openEmbedding)
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp h.isEmbedding, ?_⟩
  have he : Set.range f = Subtype.val ⁻¹' Set.range (Subtype.val ∘ f) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
  rw [he]
  exact h.isOpen_range.preimage continuous_subtype_val

private theorem pullback_snd_openEmbedding {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Z) (g : Y → Z) (hf : Continuous f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (fun z : {p : Y × X // f p.2 = g p.1} ↦ z.val.2) := by
  let U := f ⁻¹' Set.range g
  have hU : IsOpen U := hg.isOpen_range.preimage hf
  let e := hg.isEmbedding.toHomeomorph
  let q : U → Set.range g := fun x ↦ ⟨f x.val, x.property⟩
  have hq : Continuous q := (hf.comp continuous_subtype_val).subtype_mk _
  have hpoint (x : U) : g (e.symm (q x)) = f x.val :=
    congrArg Subtype.val (e.apply_symm_apply (q x))
  let E : {p : Y × X // f p.2 = g p.1} ≃ₜ U :=
    { toFun := fun z ↦ ⟨z.val.2, ⟨z.val.1, z.property.symm⟩⟩
      invFun := fun x ↦ ⟨(e.symm (q x), x.val), (hpoint x).symm⟩
      left_inv := by
        intro z
        apply Subtype.ext
        refine Prod.ext (hg.injective ?_) rfl
        exact (hpoint ⟨z.val.2, ⟨z.val.1, z.property.symm⟩⟩).trans z.property
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((e.symm.continuous.comp hq).prodMk continuous_subtype_val).subtype_mk _ }
  exact hU.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding

private theorem globalProjection_continuous : Continuous MarkedFullBaseGlobalSheet.projection :=
  PathSubgroupCover.projection_continuous MarkedFullBaseGlobalSheet.sheetSubgroup

private theorem continuous_patch_coordinates (a : Patch) :
    Continuous (fun x ↦ baseMap (patchMap a x)) := by
  have hpower := (PowerDisc.filledProjection (pathComponent a.parameter)
    (k := 2) (by decide)).continuous
  have h := (filled_baseChart_openEmbedding a).continuous.comp hpower
  refine h.congr ?_
  intro z
  exact (MarkedCompactTotalProofs.baseMap_patchMap a z).symm

theorem compact_total_continuous_aux :
    Continuous baseMap := by
  apply continuous_coinduced_dom.mpr
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · exact continuous_subtype_val.comp globalProjection_continuous
  · exact continuous_sigma continuous_patch_coordinates

private theorem locallyPathConnected_of_localHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    (f : X → Y) (hf : IsLocalHomeomorph f) : LocallyPathConnectedSpace X := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U hU hx
  obtain ⟨e, he, _⟩ := hf x
  let i : e.source → X := Subtype.val
  have hi : IsOpenEmbedding i := e.open_source.isOpenEmbedding_subtypeVal
  letI : LocallyPathConnectedSpace e.target := e.open_target.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace e.source :=
    e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let V := pathComponentIn (i ⁻¹' U) (⟨x, he⟩ : e.source)
  have hxV : (⟨x, he⟩ : e.source) ∈ V := mem_pathComponentIn_self hx
  have hV : IsOpen V := (hU.preimage hi.continuous).pathComponentIn _
  have hVU : i '' V ⊆ U := (Set.image_mono pathComponentIn_subset).trans
    (Set.image_preimage_subset i U)
  have hpath : IsPathConnected (i '' V) :=
    (isPathConnected_pathComponentIn (show (⟨x, he⟩ : e.source) ∈ i ⁻¹' U from hx)).image
      hi.continuous
  have hximage : x ∈ i '' V := ⟨⟨x, he⟩, hxV, rfl⟩
  exact Filter.mem_of_superset ((hi.isOpenMap _ hV).mem_nhds hximage)
    (hpath.subset_pathComponentIn hximage hVU)

private theorem configuration_locallyPathConnected :
    LocallyPathConnectedSpace MarkedFullBaseDescent.Configuration := by
  let B := boundary_punctured 17
  letI : LocallyPathConnectedSpace B := B.isOpen.locallyPathConnectedSpace
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : LocallyPathConnectedSpace (OnePoint ℂ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  have hopen (j : Fin 20) :
      IsOpen {p : B × OnePoint ℂ | p.2 ≠ (position p.1 j : OnePoint ℂ)} :=
    isOpen_ne_fun continuous_snd
      (OnePoint.continuous_coe.comp
        ((MarkedFullBaseDescent.position_continuous j).comp continuous_fst))
  have hconfig : IsOpen {p : B × OnePoint ℂ |
      p.2 ∉ Set.range (fun j : Fin 20 ↦ (position p.1 j : OnePoint ℂ))} := by
    convert isOpen_iInter_of_finite hopen using 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_range, not_exists, ne_comm]
  exact hconfig.locallyPathConnectedSpace

private theorem seam_openEmbedding (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (a : Patch) : IsOpenEmbedding (seam a) := by
  letI := configuration_locallyPathConnected
  letI : LocallyPathConnectedSpace MarkedFullBaseGlobalSheet.Total :=
    locallyPathConnected_of_localHomeomorph _ hcover.isLocalHomeomorph
  have hp := pullback_snd_openEmbedding _ _ globalProjection_continuous
    (movingDiscChart_openEmbedding a)
  letI := hp.locallyPathConnectedSpace
  exact hp.comp ((IsOpen.pathComponent a.sheet).isOpenEmbedding_subtypeVal.comp
    a.comparison.isOpenEmbedding)

private theorem continuous_seam (a : Patch) : Continuous (seam a) :=
  continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp a.comparison.continuous))

private theorem seam_injective (a : Patch) : Function.Injective (seam a) :=
  (pullback_snd_openEmbedding _ _ globalProjection_continuous
    (movingDiscChart_openEmbedding a)).injective.comp
    (Subtype.val_injective.comp a.comparison.injective)

private theorem patchMap_injective (a : Patch) : Function.Injective (patchMap a) := by
  rintro ⟨x, z⟩ ⟨y, w⟩ h
  have hlabel :
      pointLabel (.inr ⟨a, x, z⟩) = pointLabel (.inr ⟨a, y, w⟩) :=
    Quotient.exact h
  by_cases hz : z.val = 0 <;> by_cases hw : w.val = 0
  · simp only [pointLabel, dif_pos hz, dif_pos hw, Sum.inr.injEq] at hlabel
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst hlabel)))
      (Subtype.ext (hz.trans hw.symm))
  · simp only [pointLabel, dif_pos hz, dif_neg hw, Sum.inr_ne_inl] at hlabel
  · simp only [pointLabel, dif_neg hz, dif_pos hw, Sum.inl_ne_inr] at hlabel
  · simp only [pointLabel, dif_neg hz, dif_neg hw, Sum.inl.injEq] at hlabel
    have he := seam_injective a hlabel
    have hx : x = y := congrArg Prod.fst he
    have hz' : z.val = w.val := congrArg
      (fun q : pathComponent a.parameter × PowerDisc.Punctured ↦ q.2.val) he
    exact Prod.ext hx (Subtype.ext hz')

private theorem verticalGerm_le_of_small_seams
    (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : PowerDisc.Punctured, ‖z.val‖ < δ →
        ∃ w : PowerDisc.Punctured, ‖w.val‖ < ε ∧ seam a (u, z) = seam b (v, w)) :
    verticalGerm a u ≤ verticalGerm b v := by
  intro S hS
  obtain ⟨V, hV, hVS⟩ := Filter.mem_comap.mp (Filter.mem_map.mp hS)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, hδmatch⟩ := h ε hε
  apply Filter.mem_map.mpr
  refine Filter.mem_comap.mpr ⟨Metric.ball (0 : ℂ) δ, Metric.ball_mem_nhds _ hδ, ?_⟩
  intro z hz
  have hzδ : ‖z.val‖ < δ := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨w, hw, he⟩ := hδmatch z hzδ
  change seam a (u, z) ∈ S
  rw [he]
  exact hVS (hεV (by simpa only [Metric.mem_ball, dist_zero_right] using hw))

private theorem patch_zero_baseMap (a : Patch) (u : pathComponent a.parameter)
    (z : PowerDisc.Disc) (hz : z.val = 0) :
    baseMap (patchMap a (u, z)) = (u.val.val, (position u.val.val a.label : OnePoint ℂ)) := by
  unfold baseMap patchMap attach
  simp only [Quotient.lift_mk, Function.comp_apply, pointLabel, dif_pos hz]

private theorem punctured_match_near
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (a b : Patch) (u : pathComponent a.parameter × PowerDisc.Punctured)
    (v : pathComponent b.parameter × PowerDisc.Punctured)
    (he : seam a u = seam b v) {V : Set (pathComponent b.parameter × PowerDisc.Disc)}
    (hV : V ∈ 𝓝 (v.1, ⟨v.2.val, v.2.property.2⟩)) :
    {x | ∃ y ∈ V, patchMap a x = patchMap b y} ∈
      𝓝 (u.1, ⟨u.2.val, u.2.property.2⟩) := by
  let qa : pathComponent a.parameter × PowerDisc.Punctured →
      pathComponent a.parameter × PowerDisc.Disc :=
    fun z ↦ (z.1, ⟨z.2.val, z.2.property.2⟩)
  let qb : pathComponent b.parameter × PowerDisc.Punctured →
      pathComponent b.parameter × PowerDisc.Disc :=
    fun z ↦ (z.1, ⟨z.2.val, z.2.property.2⟩)
  have hqa : IsOpenEmbedding qa := IsOpenEmbedding.id.prodMap puncturedDisc_openEmbedding
  have hqb : Continuous qb := (IsOpenEmbedding.id.prodMap puncturedDisc_openEmbedding).continuous
  have hW : qb ⁻¹' V ∈ 𝓝 v := hqb.continuousAt hV
  have hs := seam_openEmbedding hcover b
  have hM : seam b '' (qb ⁻¹' V) ∈ 𝓝 (seam b v) :=
    hs.isOpenMap.image_mem_nhds hW
  rw [← he] at hM
  have hN := (seam_openEmbedding hcover a).continuous.continuousAt (x := u) hM
  apply Filter.mem_of_superset (hqa.isOpenMap.image_mem_nhds hN)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨qb y, hy, Quotient.sound ?_⟩
  change pointLabel (.inr ⟨a, qa x⟩) = pointLabel (.inr ⟨b, qb y⟩)
  simpa only [qa, qb, pointLabel, dif_neg x.2.property.1, dif_neg y.2.property.1,
    Sum.inl.injEq] using hxy.symm

private def zeroDisc : PowerDisc.Disc := ⟨0, by norm_num⟩

private def fillPunctured (z : PowerDisc.Punctured) : PowerDisc.Disc := ⟨z.val, z.property.2⟩

private def patchPower (a : Patch) :=
  PowerDisc.filledProjection (pathComponent a.parameter) (k := 2) (by decide)

private theorem patch_coordinates (a : Patch) (x : pathComponent a.parameter × PowerDisc.Disc) :
    baseMap (patchMap a x) = filledBaseChart a (patchPower a x) :=
  MarkedCompactTotalProofs.baseMap_patchMap a x

private theorem patchPower_zero (a : Patch) (u : pathComponent a.parameter) :
    patchPower a (u, zeroDisc) = (u, zeroDisc) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    change (0 : ℂ) ^ 2 = 0
    exact zero_pow (by decide : (2 : ℕ) ≠ 0)

private theorem patch_punctured_attachment (a : Patch)
    (x : pathComponent a.parameter × PowerDisc.Punctured) :
    patchMap a (x.1, fillPunctured x.2) = attach (.inl (seam a x)) := by
  rcases x with ⟨u, z⟩
  apply Quotient.sound
  change pointLabel (.inr ⟨a, u, fillPunctured z⟩) = pointLabel (.inl (seam a (u, z)))
  simp [pointLabel, fillPunctured, z.property.1]

private theorem centred_patch_locallyPathConnected (a : Patch) :
    LocallyPathConnectedSpace (pathComponent a.parameter) := by
  letI : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (CentredParameters a.centre (radius a.centre)) :=
    (centredParameters_open a.centre (radius a.centre)).locallyPathConnectedSpace
  exact (IsOpen.pathComponent a.parameter).locallyPathConnectedSpace

private theorem small_punctured_pathConnected {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsPathConnected {z : PowerDisc.Punctured | ‖z.val‖ < δ} := by
  let W := Metric.ball (0 : ℂ) δ \ {(0 : ℂ)}
  letI := rf7_puncturedDisc_pathConnected (0 : ℂ) 0 δ (by
    simpa only [sub_self, norm_zero] using hδ)
  let f : W → PowerDisc.Punctured := fun z ↦
    ⟨z.val, z.property.2, (show ‖z.val‖ < δ from by
      simpa only [Metric.mem_ball, dist_zero_right] using z.property.1).trans_le hδ₁⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : Set.range f = {z : PowerDisc.Punctured | ‖z.val‖ < δ} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simpa only [Set.mem_setOf_eq, f, Metric.mem_ball, dist_zero_right] using w.property.1
    · intro hz
      change ‖z.val‖ < δ at hz
      have hzball : z.val ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hz
      exact ⟨⟨z.val, hzball, z.property.1⟩, rfl⟩
  rw [← he]
  exact isPathConnected_range hf

private theorem puncturedZero_neBot :
    (Filter.comap (fun z : PowerDisc.Punctured ↦ z.val) (𝓝 (0 : ℂ))).NeBot := by
  apply Filter.comap_neBot
  intro S hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hsmall := small_punctured_pathConnected (lt_min hε zero_lt_one) (min_le_right ε 1)
  obtain ⟨z, hz, _⟩ := hsmall
  exact ⟨z, hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact (show ‖z.val‖ < min ε 1 from hz).trans_le (min_le_left ε 1))⟩

private theorem oneSided_punctured_near
    (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (hbase : u.val.val = v.val.val) (hlabel : a.label = b.label)
    (hgerm : verticalGerm a u = verticalGerm b v)
    {V : Set (pathComponent b.parameter × PowerDisc.Disc)}
    (hV : IsOpen V) (hv : (v, zeroDisc) ∈ V) :
    ∃ U : Set (pathComponent a.parameter), IsOpen U ∧ u ∈ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ U, ∀ z : PowerDisc.Punctured, ‖z.val‖ < δ →
        ∃ y : pathComponent b.parameter × PowerDisc.Punctured,
          (y.1, fillPunctured y.2) ∈ V ∧ seam a (x, z) = seam b y := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hv)
  obtain ⟨P', hPP, hPo, hvP⟩ := mem_nhds_iff.mp hP
  have hQ' : ∃ ε : ℝ, 0 < ε ∧ {z : PowerDisc.Disc | ‖z.val‖ < ε} ⊆ Q := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hQ
    refine ⟨ε, hε, fun z hz ↦ hball ?_⟩
    change ‖z.val‖ < ε at hz
    change dist z.val (0 : ℂ) < ε
    rw [dist_zero_right]
    exact hz
  obtain ⟨ε, hε, hεQ⟩ := hQ'
  let R : Set (pathComponent b.parameter × PowerDisc.Disc) :=
    P' ×ˢ {z | ‖z.val‖ < ε ^ 2}
  have hR : IsOpen R := hPo.prod (isOpen_lt continuous_subtype_val.norm continuous_const)
  have hvR : (v, zeroDisc) ∈ R := ⟨hvP, by
    change ‖(0 : ℂ)‖ < ε ^ 2
    rw [norm_zero]
    positivity⟩
  let W := filledBaseChart b '' R
  have hW : IsOpen W := (filled_baseChart_openEmbedding b).isOpenMap R hR
  have hc := continuous_patch_coordinates a
  have huW : baseMap (patchMap a (u, zeroDisc)) ∈ W := by
    refine ⟨(v, zeroDisc), hvR, ?_⟩
    rw [← patchPower_zero b v, ← patch_coordinates,
      patch_zero_baseMap b v zeroDisc rfl, patch_zero_baseMap a u zeroDisc rfl, hbase, hlabel]
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_nhds_prod_iff.mp ((hW.preimage hc).mem_nhds huW)
  letI := centred_patch_locallyPathConnected a
  obtain ⟨U, ⟨hUo, huU, hUpath⟩, hUA⟩ := (isOpen_isPathConnected_basis u).mem_iff.mp hA
  obtain ⟨d, hd, hdD⟩ := Metric.mem_nhds_iff.mp hD
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd zero_lt_one
  let K : Set (pathComponent a.parameter × PowerDisc.Punctured) :=
    U ×ˢ {z | ‖z.val‖ < δ}
  letI : PathConnectedSpace K :=
    isPathConnected_iff_pathConnectedSpace.mp (hUpath.prod
      (small_punctured_pathConnected hδ (min_le_right d 1)))
  let j : DiscSheets b.centre (powered_positions_separated b.centre).1
      (powered_positions_separated b.centre).2 b.parameter b.label →
      MarkedFullBaseGlobalSheet.Total := fun z ↦ z.val.2
  have hj := pullback_snd_openEmbedding _ _ globalProjection_continuous
    (movingDiscChart_openEmbedding b)
  have hcoords (k : K) : ∃ w ∈ R, filledBaseChart b w =
      (MarkedFullBaseGlobalSheet.projection (seam a k.val)).val := by
    have hzD : fillPunctured k.val.2 ∈ D := hdD (by
      change dist k.val.2.val (0 : ℂ) < d
      rw [dist_zero_right]
      exact (show ‖k.val.2.val‖ < δ from k.property.2).trans_le (min_le_left d 1))
    have hmem : (k.val.1, fillPunctured k.val.2) ∈ A ×ˢ D :=
      ⟨hUA (show k.val.1 ∈ U from k.property.1), hzD⟩
    have hk := hAD hmem
    change baseMap (patchMap a (k.val.1, fillPunctured k.val.2)) ∈ W at hk
    rw [patch_punctured_attachment a k.val] at hk
    exact hk
  have hjrange (k : K) : seam a k.val ∈ Set.range j := by
    obtain ⟨w, _, hw⟩ := hcoords k
    have hn : w.2.val ≠ 0 := by
      intro hz
      have hzero : w.2 = zeroDisc := Subtype.ext hz
      rw [show w = (w.1, zeroDisc) from Prod.ext rfl hzero,
        ← patchPower_zero b w.1, ← patch_coordinates,
        patch_zero_baseMap b w.1 zeroDisc rfl] at hw
      exact (MarkedFullBaseGlobalSheet.projection (seam a k.val)).property
        ⟨b.label, by rw [← hw]⟩
    let w' : pathComponent b.parameter × PowerDisc.Punctured :=
      (w.1, ⟨w.2.val, hn, w.2.property⟩)
    exact ⟨⟨(w', seam a k.val), Subtype.ext hw.symm⟩, rfl⟩
  let E := hj.isEmbedding.toHomeomorph
  let L := fun k : K ↦ E.symm ⟨seam a k.val, hjrange k⟩
  have hL (k : K) : j (L k) = seam a k.val :=
    congrArg Subtype.val (E.apply_symm_apply ⟨seam a k.val, hjrange k⟩)
  have hLc : Continuous L := E.symm.continuous.comp
    (((continuous_seam a).comp continuous_subtype_val).subtype_mk _)
  have hseed : ∃ k : K, L k ∈ pathComponent b.sheet := by
    let F := Filter.comap (fun z : PowerDisc.Punctured ↦ z.val) (𝓝 (0 : ℂ))
    letI : F.NeBot := puncturedZero_neBot
    letI : (verticalGerm a u).NeBot := Filter.map_neBot
    have hsmall : (fun z : PowerDisc.Punctured ↦ seam a (u, z)) ''
        {z | ‖z.val‖ < δ} ∈ verticalGerm a u := by
      apply Filter.mem_map.mpr
      refine Filter.mem_comap.mpr ⟨Metric.ball (0 : ℂ) δ, Metric.ball_mem_nhds _ hδ, ?_⟩
      intro z hz
      refine ⟨z, ?_, rfl⟩
      change z.val ∈ Metric.ball (0 : ℂ) δ at hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz
    have hbmem : Set.range (fun z : PowerDisc.Punctured ↦ seam b (v, z)) ∈ verticalGerm a u := by
      rw [hgerm]
      apply Filter.mem_map.mpr
      exact Filter.mem_of_superset Filter.univ_mem (fun z _ ↦ ⟨z, rfl⟩)
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem hsmall hbmem)
    let k : K := ⟨(u, z), huU, hz⟩
    refine ⟨k, ?_⟩
    have he : L k = (b.comparison (v, w)).val := hj.injective ((hL k).trans hw.symm)
    exact he.symm ▸ (b.comparison (v, w)).property
  obtain ⟨k₀, hk₀⟩ := hseed
  have hcomponent (k : K) : L k ∈ pathComponent b.sheet :=
    hk₀.trans ((PathConnectedSpace.joined k₀ k).map hLc)
  refine ⟨U, hUo, huU, δ, hδ, fun x hx z hz ↦ ?_⟩
  let k : K := ⟨(x, z), hx, hz⟩
  let y := b.comparison.symm ⟨L k, hcomponent k⟩
  have hy := b.comparison.apply_symm_apply ⟨L k, hcomponent k⟩
  have hseam : seam b y = seam a (x, z) :=
    (congrArg (j ∘ Subtype.val) hy).trans (hL k)
  have hbase_eq : baseMap (patchMap b (y.1, fillPunctured y.2)) =
      (MarkedFullBaseGlobalSheet.projection (seam a k.val)).val := by
    rw [patch_punctured_attachment b y, hseam] <;> rfl
  obtain ⟨w, hwR, hw⟩ := hcoords k
  have he := (filled_baseChart_openEmbedding b).injective
    ((patch_coordinates b (y.1, fillPunctured y.2)).symm.trans (hbase_eq.trans hw.symm))
  have hyP : y.1 ∈ P' := (congrArg Prod.fst he).symm ▸ hwR.1
  have hyQ : fillPunctured y.2 ∈ Q := by
    apply hεQ
    have hnorm := hwR.2
    rw [← he] at hnorm
    change ‖y.2.val ^ 2‖ < ε ^ 2 at hnorm
    rw [norm_pow] at hnorm
    change ‖y.2.val‖ < ε
    nlinarith [norm_nonneg y.2.val]
  exact ⟨y, hPQ ⟨hPP hyP, hyQ⟩, hseam.symm⟩

private theorem seam_parameter_eq (a b : Patch)
    (x : pathComponent a.parameter × PowerDisc.Punctured)
    (y : pathComponent b.parameter × PowerDisc.Punctured)
    (h : seam a x = seam b y) : x.1.val.val = y.1.val.val := by
  have he := (patch_punctured_attachment a x).trans
    ((congrArg (fun t ↦ attach (.inl t)) h).trans (patch_punctured_attachment b y).symm)
  have hcoords := congrArg baseMap he
  rw [patch_coordinates, patch_coordinates] at hcoords
  exact congrArg Prod.fst hcoords

private theorem parameter_injective (a : Patch) :
    Function.Injective (fun u : pathComponent a.parameter ↦ u.val.val) :=
  Subtype.val_injective.comp Subtype.val_injective

private theorem small_seam_germ_le
    (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (hbase : u.val.val = v.val.val) (hlabel : a.label = b.label)
    {d : ℝ} (hd : 0 < d)
    (ht : ∀ z : PowerDisc.Punctured, ‖z.val‖ < d →
      ∃ y : pathComponent b.parameter × PowerDisc.Punctured, seam a (u, z) = seam b y) :
    verticalGerm a u ≤ verticalGerm b v := by
  apply verticalGerm_le_of_small_seams a b u v
  intro ε hε
  let R : Set (pathComponent b.parameter × PowerDisc.Disc) := {w | ‖w.2.val‖ < ε ^ 2}
  have hR : IsOpen R :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const
  have hvR : (v, zeroDisc) ∈ R := by
    change ‖(0 : ℂ)‖ < ε ^ 2
    rw [norm_zero]
    positivity
  let W := filledBaseChart b '' R
  have hW : IsOpen W := (filled_baseChart_openEmbedding b).isOpenMap R hR
  have huW : baseMap (patchMap a (u, zeroDisc)) ∈ W := by
    refine ⟨(v, zeroDisc), hvR, ?_⟩
    rw [← patchPower_zero b v, ← patch_coordinates,
      patch_zero_baseMap b v zeroDisc rfl, patch_zero_baseMap a u zeroDisc rfl, hbase, hlabel]
  have hsection : Continuous (fun z : PowerDisc.Disc ↦ (u, z)) :=
    continuous_const.prodMk continuous_id
  have hc := (continuous_patch_coordinates a).comp hsection
  have hn := (hW.preimage hc).mem_nhds huW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min r d, lt_min hr hd, fun z hz ↦ ?_⟩
  obtain ⟨y, hy⟩ := ht z (hz.trans_le (min_le_right _ _))
  have hyv : y.1 = v := parameter_injective b ((seam_parameter_eq a b (u, z) y hy).symm.trans hbase)
  have hzW := hrW (show fillPunctured z ∈ Metric.ball zeroDisc r by
    change dist z.val (0 : ℂ) < r
    rw [dist_zero_right]
    exact hz.trans_le (min_le_left _ _))
  change baseMap (patchMap a (u, fillPunctured z)) ∈ W at hzW
  rw [patch_punctured_attachment a (u, z), hy, ← patch_punctured_attachment b y,
    patch_coordinates] at hzW
  obtain ⟨w, hw, he⟩ := hzW
  have he' := (filled_baseChart_openEmbedding b).injective he
  rw [he'] at hw
  change ‖y.2.val ^ 2‖ < ε ^ 2 at hw
  rw [norm_pow] at hw
  exact ⟨y.2, by nlinarith [norm_nonneg y.2.val],
    hy.trans (congrArg (fun v' ↦ seam b (v', y.2)) hyv)⟩

private theorem centre_match_near
    (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (hbase : u.val.val = v.val.val) (hlabel : a.label = b.label)
    (hgerm : verticalGerm a u = verticalGerm b v)
    {V : Set (pathComponent b.parameter × PowerDisc.Disc)} (hV : V ∈ 𝓝 (v, zeroDisc)) :
    {x | ∃ y ∈ V, patchMap a x = patchMap b y} ∈ 𝓝 (u, zeroDisc) := by
  obtain ⟨V', hVV, hVo, hvV⟩ := mem_nhds_iff.mp hV
  obtain ⟨B, hBo, hvB, e, he, hb⟩ :=
    oneSided_punctured_near b a v u hbase.symm hlabel.symm hgerm.symm
      isOpen_univ (Set.mem_univ _)
  have hc : Continuous (fun y : pathComponent b.parameter × PowerDisc.Disc ↦ (y.1, zeroDisc)) :=
    continuous_fst.prodMk continuous_const
  obtain ⟨A, hAo, huA, d, hd, ha⟩ :=
    oneSided_punctured_near a b u v hbase hlabel hgerm
      (hVo.inter ((hVo.preimage hc).inter
        (hBo.preimage continuous_fst))) ⟨hvV, hvV, hvB⟩
  let D : Set PowerDisc.Disc := {z | ‖z.val‖ < d}
  have hD : IsOpen D := isOpen_lt continuous_subtype_val.norm continuous_const
  have hzD : zeroDisc ∈ D := by simpa only [D, Set.mem_setOf_eq, zeroDisc, norm_zero] using hd
  apply Filter.mem_of_superset ((hAo.prod hD).mem_nhds ⟨huA, hzD⟩)
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  by_cases hn : z.val = 0
  · have hz0 : z = zeroDisc := Subtype.ext hn
    subst z
    have hs := small_punctured_pathConnected (lt_min hd zero_lt_one) (min_le_right d 1)
    obtain ⟨w, hw, _⟩ := hs
    obtain ⟨y, hy, hxy⟩ := ha x hx w
      ((show ‖w.val‖ < min d 1 from hw).trans_le (min_le_left d 1))
    have hxybase := seam_parameter_eq a b (x, w) y hxy
    have hxygerm : verticalGerm a x = verticalGerm b y.1 := by
      apply le_antisymm
      · exact small_seam_germ_le a b x y.1 hxybase hlabel hd
          (fun t ht ↦ by obtain ⟨p, _, hp⟩ := ha x hx t ht; exact ⟨p, hp⟩)
      · exact small_seam_germ_le b a y.1 x hxybase.symm hlabel.symm he
          (fun t ht ↦ by obtain ⟨p, _, hp⟩ := hb y.1 hy.2.2 t ht; exact ⟨p, hp⟩)
    have hy0 : (y.1, zeroDisc) ∈ V' := hy.2.1
    refine ⟨(y.1, zeroDisc), hVV hy0, Quotient.sound ?_⟩
    change pointLabel (.inr ⟨a, x, zeroDisc⟩) = pointLabel (.inr ⟨b, y.1, zeroDisc⟩)
    have hleft : pointLabel (.inr ⟨a, x, zeroDisc⟩) =
        .inr (x.val.val, a.label, verticalGerm a x) := by
      simp [pointLabel, zeroDisc]
    have hright : pointLabel (.inr ⟨b, y.1, zeroDisc⟩) =
        .inr (y.1.val.val, b.label, verticalGerm b y.1) := by
      simp [pointLabel, zeroDisc]
    exact hleft.trans ((congrArg Sum.inr (Prod.ext hxybase (Prod.ext hlabel hxygerm))).trans
      hright.symm)
  · let w : PowerDisc.Punctured := ⟨z.val, hn, z.property⟩
    obtain ⟨y, hy, hxy⟩ := ha x hx w hz
    refine ⟨(y.1, fillPunctured y.2), hVV hy.1, ?_⟩
    exact (patch_punctured_attachment a (x, w)).trans
      ((congrArg (fun t ↦ attach (.inl t)) hxy).trans (patch_punctured_attachment b y).symm)

private theorem openPartialHomeomorph_of_matching {X Y T : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y]
    (f : X → T) (g : Y → T) (hf : Function.Injective f) (hg : Function.Injective g)
    (hab : ∀ x y, f x = g y → ∀ V ∈ 𝓝 y, {z | ∃ w ∈ V, f z = g w} ∈ 𝓝 x)
    (hba : ∀ y x, g y = f x → ∀ V ∈ 𝓝 x, {z | ∃ w ∈ V, g z = f w} ∈ 𝓝 y) :
    ∃ e : OpenPartialHomeomorph X Y,
      e.source = f ⁻¹' range g ∧ e.target = g ⁻¹' range f ∧
      ∀ x y, (x ∈ e.source ∧ e x = y) ↔ f x = g y := by
  classical
  let S := f ⁻¹' range g
  let U := g ⁻¹' range f
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun x ⟨y, hy⟩ ↦
    Filter.mem_of_superset (hab x y hy.symm (Set.univ : Set Y) Filter.univ_mem)
      (fun _ ⟨w, _, h⟩ ↦ ⟨w, h.symm⟩)
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun y ⟨x, hx⟩ ↦
    Filter.mem_of_superset (hba y x hx.symm (Set.univ : Set X) Filter.univ_mem)
      (fun _ ⟨w, _, h⟩ ↦ ⟨w, h.symm⟩)
  let F : X → Y := fun x ↦ if hx : x ∈ S then Classical.choose hx else Classical.choice ‹Nonempty Y›
  let G : Y → X := fun y ↦ if hy : y ∈ U then Classical.choose hy else Classical.choice ‹Nonempty X›
  have hF (x : X) (hx : x ∈ S) : g (F x) = f x := by
    rw [show F x = Classical.choose hx by exact dif_pos hx]
    exact Classical.choose_spec hx
  have hG (y : Y) (hy : y ∈ U) : f (G y) = g y := by
    rw [show G y = Classical.choose hy by exact dif_pos hy]
    exact Classical.choose_spec hy
  have hFU : Set.MapsTo F S U := fun x hx ↦ ⟨x, (hF x hx).symm⟩
  have hGS : Set.MapsTo G U S := fun y hy ↦ ⟨y, (hG y hy).symm⟩
  let e : OpenPartialHomeomorph X Y :=
    { toFun := F
      invFun := G
      source := S
      target := U
      map_source' := hFU
      map_target' := hGS
      left_inv' := fun x hx ↦ hf ((hG (F x) (hFU hx)).trans (hF x hx))
      right_inv' := fun y hy ↦ hg ((hF (G y) (hGS hy)).trans (hG y hy))
      open_source := hS
      open_target := hU
      continuousOn_toFun := by
        intro x hx
        apply ContinuousAt.continuousWithinAt
        refine Filter.tendsto_def.mpr fun V hV ↦ ?_
        apply Filter.mem_of_superset (hab x (F x) (hF x hx).symm V hV)
        rintro z ⟨w, hw, hzw⟩
        have h : F z = w := hg ((hF z ⟨w, hzw.symm⟩).trans hzw)
        change F z ∈ V
        rwa [h]
      continuousOn_invFun := by
        intro y hy
        apply ContinuousAt.continuousWithinAt
        refine Filter.tendsto_def.mpr fun V hV ↦ ?_
        apply Filter.mem_of_superset (hba y (G y) (hG y hy).symm V hV)
        rintro z ⟨w, hw, hzw⟩
        have h : G z = w := hf ((hG z ⟨w, hzw.symm⟩).trans hzw)
        change G z ∈ V
        rwa [h] }
  refine ⟨e, rfl, rfl, fun x y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hx, rfl⟩
    exact (hF x hx).symm
  · intro h
    have hx : x ∈ S := ⟨y, h.symm⟩
    exact ⟨hx, hg ((hF x hx).trans h)⟩

private theorem patch_match_near
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) (a b : Patch)
    (x : pathComponent a.parameter × PowerDisc.Disc)
    (y : pathComponent b.parameter × PowerDisc.Disc)
    (h : patchMap a x = patchMap b y)
    (V : Set (pathComponent b.parameter × PowerDisc.Disc)) (hV : V ∈ 𝓝 y) :
    {z | ∃ w ∈ V, patchMap a z = patchMap b w} ∈ 𝓝 x := by
  rcases x with ⟨u, z⟩
  rcases y with ⟨v, w⟩
  have hl : pointLabel (.inr ⟨a, u, z⟩) = pointLabel (.inr ⟨b, v, w⟩) :=
    Quotient.exact h
  by_cases hz : z.val = 0 <;> by_cases hw : w.val = 0
  · simp only [pointLabel, dif_pos hz, dif_pos hw, Sum.inr.injEq, Prod.mk.injEq] at hl
    have hzz : z = zeroDisc := Subtype.ext hz
    have hww : w = zeroDisc := Subtype.ext hw
    subst z
    subst w
    exact centre_match_near a b u v hl.1 hl.2.1 hl.2.2 hV
  · simp only [pointLabel, dif_pos hz, dif_neg hw, Sum.inr_ne_inl] at hl
  · simp only [pointLabel, dif_neg hz, dif_pos hw, Sum.inl_ne_inr] at hl
  · simp only [pointLabel, dif_neg hz, dif_neg hw, Sum.inl.injEq] at hl
    exact punctured_match_near hcover a b (u, ⟨z.val, hz, z.property⟩)
      (v, ⟨w.val, hw, w.property⟩) hl hV

theorem compact_total_overlap_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) (a b : Patch) :
    ∃ e : OpenPartialHomeomorph (pathComponent a.parameter × PowerDisc.Disc)
        (pathComponent b.parameter × PowerDisc.Disc),
      e.source = patchMap a ⁻¹' range (patchMap b) ∧
      e.target = patchMap b ⁻¹' range (patchMap a) ∧
      ∀ x y, (x ∈ e.source ∧ e x = y) ↔ patchMap a x = patchMap b y := by
  letI : Nonempty (pathComponent a.parameter × PowerDisc.Disc) :=
    ⟨⟨⟨a.parameter, Joined.refl a.parameter⟩, zeroDisc⟩⟩
  letI : Nonempty (pathComponent b.parameter × PowerDisc.Disc) :=
    ⟨⟨⟨b.parameter, Joined.refl b.parameter⟩, zeroDisc⟩⟩
  exact openPartialHomeomorph_of_matching (patchMap a) (patchMap b)
    (patchMap_injective a) (patchMap_injective b) (patch_match_near hcover a b)
    (patch_match_near hcover b a)

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
