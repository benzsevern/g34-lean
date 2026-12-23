module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Auxiliary target for separation of the marked filled total. -/

noncomputable section

open Filter Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseCentredChart MarkedMovingDiscFill
open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (radius powered_positions_separated)

local notation "Sheets" => MarkedFullBaseGlobalSheet.Total
local notation "Disc" => PowerDisc.Disc
local notation "Punctured" => PowerDisc.Punctured

/-- A sufficiently small connected punctured cylinder lands in the other chart's
pullback. Any seam intersection places its entire image in the chosen component. -/
private theorem small_cylinder_match
    (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (hbase : u.val.val = v.val.val) (hlabel : a.label = b.label) :
    ∃ (U : Set (pathComponent a.parameter)) (δ : ℝ), IsOpen U ∧ u ∈ U ∧ 0 < δ ∧
      ((∃ x ∈ U, ∃ z : Punctured, ‖z.val‖ < δ ∧ ∃ y, seam a (x, z) = seam b y) →
        ∀ x ∈ U, ∀ z : Punctured, ‖z.val‖ < δ → ∃ y, seam a (x, z) = seam b y) := by
  let W := range (filledBaseChart b)
  have hW : IsOpen W := (filled_baseChart_openEmbedding b).isOpen_range
  have hc := continuous_patch_coordinates a
  have huW : baseMap (patchMap a (u, zeroDisc)) ∈ W := by
    refine ⟨(v, zeroDisc), ?_⟩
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
  have hcoords (k : K) : ∃ w, filledBaseChart b w =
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
    obtain ⟨w, hw⟩ := hcoords k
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
  refine ⟨U, δ, hUo, huU, hδ, ?_⟩
  rintro ⟨x₀, hx₀, z₀, hz₀, y₀, h₀⟩ x hx z hz
  let k₀ : K := ⟨(x₀, z₀), hx₀, hz₀⟩
  let k : K := ⟨(x, z), hx, hz⟩
  have he : L k₀ = (b.comparison y₀).val := hj.injective ((hL k₀).trans h₀)
  have hk₀ : L k₀ ∈ pathComponent b.sheet := he.symm ▸ (b.comparison y₀).property
  have hk : L k ∈ pathComponent b.sheet :=
    hk₀.trans ((PathConnectedSpace.joined k₀ k).map hLc)
  let y := b.comparison.symm ⟨L k, hk⟩
  have hy := b.comparison.apply_symm_apply ⟨L k, hk⟩
  exact ⟨y, ((congrArg (j ∘ Subtype.val) hy).trans (hL k)).symm⟩

private def sheetAttachment (x : Sheets) : Total := attach (.inl x)

private theorem sheetAttachment_injective : Function.Injective sheetAttachment :=
  fun _ _ h ↦ Sum.inl_injective (Quotient.exact h : pointLabel (.inl _) = pointLabel (.inl _))

private def fillSeam (a : Patch) : pathComponent a.parameter × Punctured →
    pathComponent a.parameter × Disc := fun z ↦ (z.1, fillPunctured z.2)

private theorem fillSeam_openEmbedding (a : Patch) : IsOpenEmbedding (fillSeam a) :=
  IsOpenEmbedding.id.prodMap puncturedDisc_openEmbedding

private theorem sheetAttachment_open : IsOpenMap sheetAttachment := by
  intro U hU
  apply isOpen_coinduced.mpr
  refine isOpen_sum_iff.mpr ⟨?_, isOpen_sigma_iff.mpr (fun a ↦ ?_)⟩
  · change IsOpen (sheetAttachment ⁻¹' (sheetAttachment '' U))
    rwa [Set.preimage_image_eq _ sheetAttachment_injective]
  · change IsOpen (patchMap a ⁻¹' (sheetAttachment '' U))
    have he : patchMap a ⁻¹' (sheetAttachment '' U) = fillSeam a '' (seam a ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hl : pointLabel (.inl y) = pointLabel (.inr ⟨a, x⟩) := Quotient.exact hxy
        by_cases hz : x.2.val = 0
        · simp only [pointLabel, dif_pos hz, Sum.inl_ne_inr] at hl
        · refine ⟨(x.1, ⟨x.2.val, hz, x.2.property⟩), ?_, rfl⟩
          simp only [pointLabel, dif_neg hz, Sum.inl.injEq] at hl
          change seam a (x.1, ⟨x.2.val, hz, x.2.property⟩) ∈ U
          rwa [← hl]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨seam a z, hz, (patch_punctured_attachment a z).symm⟩
    rw [he]
    exact (fillSeam_openEmbedding a).isOpenMap _ (hU.preimage (continuous_seam a))

public theorem patchMap_open (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (a : Patch) : IsOpenMap (patchMap a) := by
  intro U hU
  apply isOpen_coinduced.mpr
  refine isOpen_sum_iff.mpr ⟨?_, isOpen_sigma_iff.mpr (fun b ↦ ?_)⟩
  · change IsOpen (sheetAttachment ⁻¹' (patchMap a '' U))
    have he : sheetAttachment ⁻¹' (patchMap a '' U) = seam a '' (fillSeam a ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hl : pointLabel (.inr ⟨a, x⟩) = pointLabel (.inl y) := Quotient.exact hxy
        by_cases hz : x.2.val = 0
        · simp only [pointLabel, dif_pos hz, Sum.inr_ne_inl] at hl
        · simp only [pointLabel, dif_neg hz, Sum.inl.injEq] at hl
          exact ⟨(x.1, ⟨x.2.val, hz, x.2.property⟩), hx, hl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨fillSeam a z, hz, patch_punctured_attachment a z⟩
    rw [he]
    exact (seam_openEmbedding hcover a).isOpenMap _
      (hU.preimage (fillSeam_openEmbedding a).continuous)
  · change IsOpen (patchMap b ⁻¹' (patchMap a '' U))
    obtain ⟨e, _, _, he⟩ := compact_total_overlap hcover b a
    have hs : patchMap b ⁻¹' (patchMap a '' U) = e.source ∩ e ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨hx, rfl⟩ := (he x y).mpr hxy.symm
        exact ⟨hx, hy⟩
      · rintro ⟨hx, hU'⟩
        exact ⟨e x, hU', ((he x (e x)).mp ⟨hx, rfl⟩).symm⟩
    rw [hs]
    exact e.continuousOn.isOpen_inter_preimage e.open_source hU

private theorem small_slice_mem (a : Patch) (u : pathComponent a.parameter)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : Punctured ↦ seam a (u, z)) '' {z | ‖z.val‖ < δ} ∈ verticalGerm a u := by
  apply Filter.mem_map.mpr
  refine Filter.mem_comap.mpr ⟨Metric.ball (0 : ℂ) δ, Metric.ball_mem_nhds _ hδ, ?_⟩
  intro z hz
  refine ⟨z, ?_, rfl⟩
  change z.val ∈ Metric.ball (0 : ℂ) δ at hz
  rwa [Metric.mem_ball, dist_zero_right] at hz

private def smallDisc (δ : ℝ) : Set Disc := {z | ‖z.val‖ < δ}

private theorem cylinders_match_centres (a b : Patch)
    {U : Set (pathComponent a.parameter)} {V : Set (pathComponent b.parameter)}
    {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    {x : pathComponent a.parameter × Disc} {y : pathComponent b.parameter × Disc}
    (hx : x ∈ U ×ˢ smallDisc d) (hy : y ∈ V ×ˢ smallDisc e)
    (hxy : patchMap a x = patchMap b y) :
    ∃ u ∈ U, ∃ z : Punctured, ‖z.val‖ < d ∧
      ∃ v ∈ V, ∃ w : Punctured, ‖w.val‖ < e ∧ seam a (u, z) = seam b (v, w) := by
  have hl : pointLabel (.inr ⟨a, x⟩) = pointLabel (.inr ⟨b, y⟩) := Quotient.exact hxy
  by_cases hz : x.2.val = 0 <;> by_cases hw : y.2.val = 0
  · simp only [pointLabel, dif_pos hz, dif_pos hw, Sum.inr.injEq, Prod.mk.injEq] at hl
    letI := puncturedZero_neBot
    haveI : (verticalGerm a x.1).NeBot := Filter.map_neBot
    obtain ⟨_, ⟨z, hz', rfl⟩, w, hw', h⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (small_slice_mem a x.1 hd) (hl.2.2.symm ▸ small_slice_mem b y.1 he))
    exact ⟨x.1, hx.1, z, hz', y.1, hy.1, w, hw', h.symm⟩
  · simp only [pointLabel, dif_pos hz, dif_neg hw, Sum.inr_ne_inl] at hl
  · simp only [pointLabel, dif_neg hz, dif_pos hw, Sum.inl_ne_inr] at hl
  · simp only [pointLabel, dif_neg hz, dif_neg hw, Sum.inl.injEq] at hl
    exact ⟨x.1, hx.1, ⟨x.2.val, hz, x.2.property⟩, hx.2,
      y.1, hy.1, ⟨y.2.val, hw, y.2.property⟩, hy.2, hl⟩

private theorem separate_centres
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (hbase : u.val.val = v.val.val) (hlabel : a.label = b.label)
    (hne : patchMap a (u, zeroDisc) ≠ patchMap b (v, zeroDisc)) :
    ∃ U V : Set Total, IsOpen U ∧ IsOpen V ∧
      patchMap a (u, zeroDisc) ∈ U ∧ patchMap b (v, zeroDisc) ∈ V ∧ Disjoint U V := by
  obtain ⟨U, d, hU, hu, hd, ha⟩ := small_cylinder_match a b u v hbase hlabel
  obtain ⟨V, e, hV, hv, he, hb⟩ := small_cylinder_match b a v u hbase.symm hlabel.symm
  have hopen (δ : ℝ) : IsOpen (smallDisc δ) :=
    isOpen_lt continuous_subtype_val.norm continuous_const
  have hzero {δ : ℝ} (hδ : 0 < δ) : zeroDisc ∈ smallDisc δ := by
    simpa only [smallDisc, mem_setOf_eq, zeroDisc, norm_zero] using hδ
  refine ⟨_, _, patchMap_open hcover a _ (hU.prod (hopen d)),
    patchMap_open hcover b _ (hV.prod (hopen e)),
    ⟨_, ⟨hu, hzero hd⟩, rfl⟩, ⟨_, ⟨hv, hzero he⟩, rfl⟩, ?_⟩
  refine Set.disjoint_left.mpr (fun p ⟨x, hx, hxP⟩ ⟨y, hy, hyP⟩ ↦ ?_)
  obtain ⟨u', hu', z, hz, v', hv', w, hw, h⟩ :=
    cylinders_match_centres a b hd he hx hy (hxP.trans hyP.symm)
  have hgerm : verticalGerm a u = verticalGerm b v :=
    le_antisymm
      (small_seam_germ_le a b u v hbase hlabel hd (ha ⟨u', hu', z, hz, (v', w), h⟩ u hu))
      (small_seam_germ_le b a v u hbase.symm hlabel.symm he
        (hb ⟨v', hv', w, hw, (u', z), h.symm⟩ v hv))
  apply hne
  apply Quotient.sound
  change pointLabel (.inr ⟨a, u, zeroDisc⟩) = pointLabel (.inr ⟨b, v, zeroDisc⟩)
  simp only [pointLabel, show zeroDisc.val = 0 from rfl, dif_pos, Sum.inr.injEq, Prod.mk.injEq]
  exact ⟨hbase, hlabel, hgerm⟩

private theorem representative (p : Total) :
    (∃ x : Sheets, sheetAttachment x = p) ∨
      (∃ (a : Patch) (u : pathComponent a.parameter), patchMap a (u, zeroDisc) = p) := by
  refine Quotient.inductionOn p (fun q ↦ ?_)
  rcases q with x | ⟨a, u, z⟩
  · exact Or.inl ⟨x, rfl⟩
  · by_cases hz : z.val = 0
    · have he : z = zeroDisc := Subtype.ext hz
      subst z
      exact Or.inr ⟨a, u, rfl⟩
    · exact Or.inl ⟨seam a (u, ⟨z.val, hz, z.property⟩),
        (patch_punctured_attachment a (u, ⟨z.val, hz, z.property⟩)).symm⟩

private theorem sheet_ne_centre_coordinates (x : Sheets) (a : Patch)
    (u : pathComponent a.parameter) :
    baseMap (sheetAttachment x) ≠ baseMap (patchMap a (u, zeroDisc)) := by
  intro h
  rw [patch_zero_baseMap a u zeroDisc rfl] at h
  change (MarkedFullBaseGlobalSheet.projection x).val =
    (u.val.val, (position u.val.val a.label : OnePoint ℂ)) at h
  exact (MarkedFullBaseGlobalSheet.projection x).property ⟨a.label, by rw [h]⟩

public section

theorem compact_total_t2_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) :
    @T2Space Total totalTopology := by
  refine ⟨fun p q hne ↦ ?_⟩
  by_cases hbase : baseMap p = baseMap q
  · rcases representative p with ⟨x, rfl⟩ | ⟨a, u, rfl⟩ <;>
      rcases representative q with ⟨y, rfl⟩ | ⟨b, v, rfl⟩
    · have hxy : x ≠ y := fun h ↦ hne (congrArg sheetAttachment h)
      have he : MarkedFullBaseGlobalSheet.projection x =
          MarkedFullBaseGlobalSheet.projection y := Subtype.ext hbase
      obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := hcover.isSeparatedMap x y he hxy
      exact ⟨_, _, sheetAttachment_open _ hU, sheetAttachment_open _ hV,
        ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, Set.disjoint_image_of_injective sheetAttachment_injective hd⟩
    · exact (sheet_ne_centre_coordinates x b v hbase).elim
    · exact (sheet_ne_centre_coordinates y a u hbase.symm).elim
    · rw [patch_zero_baseMap a u zeroDisc rfl, patch_zero_baseMap b v zeroDisc rfl] at hbase
      have hparam : u.val.val = v.val.val := congrArg Prod.fst hbase
      have hpos := congrArg Prod.snd hbase
      change (position u.val.val a.label : OnePoint ℂ) =
        (position v.val.val b.label : OnePoint ℂ) at hpos
      rw [← hparam] at hpos
      have hlabel := MarkedFullBaseGlobalSheet.position_injective u.val.val
        hpos
      exact separate_centres hcover a b u v hparam hlabel hne
  · obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hbase
    exact ⟨_, _, hU.preimage compact_total_continuous, hV.preimage compact_total_continuous,
      hp, hq, Disjoint.preimage baseMap hd⟩

#print axioms compact_total_t2_aux

end

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
