module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.CompactFibreOfFinitePatchesDefs
public import HodgeLean.Foundations.Library.Hurwitz.FiniteCoveringProper
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeam

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorff
import HodgeLean.Foundations.Program.HurwitzPrymCovSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches

open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (centredSphereMove)
open MarkedMovingDiscFill (discModelPoint movingDiscChart)
open MarkedCompactFibreSeam (canonicalPatchParameter centred_move_eq fillCoordinate patch_through_marked_sheet punctured_pathConnected)
open MarkedFullBaseGlobalSheet (centreCover centre_branch radius powered_positions_separated)

local notation "B" => boundary_punctured 17

private theorem pathGraph_base {b : B} {h : PrintedFibreMonodromyAgreement}
    {x : (centreCover b).C} {y : CompactFibre b}
    (hxy : (x, y) ∈ printedFibrePathGraph h b) :
    (centreCover b).map x = (baseMap y.val).2 := by
  obtain ⟨s, p, hx, hy⟩ := hxy
  have hp := ((centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
    p (Classical.choose (h b))).property
  change x = _ at hx
  change y.val = _ at hy
  exact ((congrArg (centreCover b).map hx).trans (congrArg Subtype.val hp)).trans
    (congrArg (fun z ↦ (baseMap z).2) hy).symm

theorem regularRegion_isCompact_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    IsCompact (regularRegion b) := by
  let D := centreCover b
  let W : Set (OnePoint ℂ) := (⋃ j, branchWindow b j)ᶜ
  have hW : IsClosed W :=
    (isOpen_iUnion fun _ ↦ OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).isClosed_compl
  have hregular {w : OnePoint ℂ} (hw : w ∈ W) : w ∉ range D.branch := by
    rintro ⟨j, rfl⟩
    apply hw
    rw [show D.branch = _ from centre_branch b]
    exact mem_iUnion.mpr ⟨j, _, Metric.mem_ball_self
      (div_pos (powered_positions_separated b).1 (by norm_num)), rfl⟩
  let A : Set D.C := D.map ⁻¹' W
  let : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  have hA : IsCompact A := (hW.preimage D.holomorphic_map.continuous).isCompact
  let g : A → D.puncturedSurface := fun x ↦ ⟨x.val, hregular x.property⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  obtain ⟨F, hF⟩ := exists_continuous_regular_graph hcover h b
  have hY := (punctured_fibre_path_graph_unique_aux hcover h b).2
  have hX := (punctured_fibre_path_graph_unique_aux hcover h b).1
  have he : range (F ∘ g) = regularRegion b := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change (baseMap (F (g x)).val).2 ∈ W
      rw [← pathGraph_base (hF (g x))]
      exact x.property
    · intro hy
      obtain ⟨x, hx, _⟩ := hY y (hregular hy)
      have hxW : D.map x ∈ W := (pathGraph_base hx).symm ▸ hy
      let u : A := ⟨x, hxW⟩
      obtain ⟨v, _, hv⟩ := hX x (hregular hxW)
      exact ⟨u, (hv (F (g u)) (hF (g u))).trans (hv y hx).symm⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  rw [← he]
  exact isCompact_range (F.continuous.comp hg)

private theorem fibreSheets_finite
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (q : MarkedFullBaseDescent.Configuration) :
    (MarkedFullBaseGlobalSheet.projection ⁻¹' {q}).Finite := by
  let b := q.val.1
  let D := centreCover b
  let A := D.map ⁻¹' {q.val.2}
  obtain ⟨x₀, hx₀⟩ := D.surjective q.val.2
  have hA : A.Finite := by
    apply (finite_range (fun g : PrintedReflectionGroup ↦ g • x₀)).subset
    intro x hx
    obtain ⟨g, hg⟩ := D.galois.2 x₀ x (hx₀.trans (mem_singleton_iff.mp hx).symm)
    exact ⟨g, hg⟩
  have hq : q.val.2 ∉ range D.branch := by
    rw [show D.branch = _ from centre_branch b]
    exact q.property
  obtain ⟨F, hF⟩ := exists_continuous_regular_graph hcover h b
  let G (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {q}) : CompactFibre b :=
    ⟨attach (.inl w.val), congrArg (fun v : MarkedFullBaseDescent.Configuration ↦ v.val.1)
      (mem_singleton_iff.mp w.property)⟩
  let g : A → CompactFibre b := fun x ↦
    F ⟨x.val, fun hn ↦ hq ((mem_singleton_iff.mp x.property) ▸ hn)⟩
  let : Finite A := hA.to_subtype
  have hr : range G ⊆ range g := by
    rintro _ ⟨w, rfl⟩
    have hw : (baseMap (G w).val).2 = q.val.2 :=
      congrArg (fun v : MarkedFullBaseDescent.Configuration ↦ v.val.2)
        (mem_singleton_iff.mp w.property)
    obtain ⟨x, hx, _⟩ := (punctured_fibre_path_graph_unique_aux hcover h b).2
      (G w) (fun hn ↦ hq (hw ▸ hn))
    let u : A := ⟨x, mem_singleton_iff.mpr ((pathGraph_base hx).trans hw)⟩
    obtain ⟨y, _, hy⟩ := (punctured_fibre_path_graph_unique_aux hcover h b).1 x
      (fun hn ↦ hq ((mem_singleton_iff.mp u.property) ▸ hn))
    let t : D.puncturedSurface := ⟨x, fun hn ↦ hq ((mem_singleton_iff.mp u.property) ▸ hn)⟩
    exact ⟨u, (hy (F t) (hF t)).trans (hy (G w) hx).symm⟩
  have hi : Function.Injective G := by
    intro x y hxy
    apply Subtype.ext
    exact Sum.inl_injective (Quotient.exact (congrArg Subtype.val hxy) :
      pointLabel (.inl x.val) = pointLabel (.inl y.val))
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun x ↦ (⟨G x, hr ⟨x, rfl⟩⟩ : range g))
    (fun _ _ he ↦ hi (congrArg Subtype.val he)))

private theorem attachedDisc_continuous {b : B} (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = b) : Continuous (attachedFibreDisc a u hu) := by
  apply Continuous.subtype_mk
  exact continuous_coinduced_rng.comp
    (continuous_inr.comp ((continuous_sigmaMk (i := a)).comp
      (continuous_const.prodMk continuous_id)))

private theorem patch_attach_of_ne_zero (a : Patch) (u : pathComponent a.parameter)
    (z : PowerDisc.Punctured) :
    patchMap a (u, fillCoordinate z) = attach (.inl (seam a (u, z))) :=
  Quotient.sound (show pointLabel _ = pointLabel _ by
    have hz : (fillCoordinate z).val ≠ 0 := z.property.1
    simp only [pointLabel, dite_eq_right hz]
    exact congrArg (fun v : PowerDisc.Punctured ↦ Sum.inl (seam a (u, v)))
      (Subtype.ext (show (fillCoordinate z).val = z.val from rfl)))

private theorem centredDisc_base {b : B} (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = b) (ha : a.centre = b) (z : PowerDisc.Disc) :
    (baseMap (attachedFibreDisc a u hu z).val).2 =
      ((position b a.label + (radius b : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ) := by
  change (baseMap (patchMap a (u, z))).2 = _
  rw [MarkedCompactTotalProofs.baseMap_patchMap]
  change centredSphereMove a.centre u.val
    ((position a.centre a.label + (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ) = _
  rw [centred_move_eq a u (hu.trans ha.symm), ha]

private theorem disc_zero_mem_closure (z₀ : PowerDisc.Disc) (hz₀ : z₀.val = 0) :
    z₀ ∈ closure {z : PowerDisc.Disc | z.val ≠ 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨⟨(t : ℂ), ?_⟩, ?_, ?_⟩
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht₁
  · change (t : ℂ) ≠ 0
    exact_mod_cast ht.ne'
  · change dist z₀.val (t : ℂ) < ε
    simpa only [hz₀, dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htε

private def halfDisc : Set PowerDisc.Disc := {z | ‖z.val‖ ≤ (1 / 2 : ℝ)}

private def probeRoot : PowerDisc.Punctured :=
  ⟨1 / 4, by norm_num, by norm_num [norm_div, Complex.norm_ofNat]⟩

private def probe (b : B) (j : Fin 20) : MarkedFullBaseDescent.Configuration :=
  movingDiscChart b (powered_positions_separated b).1 (powered_positions_separated b).2
    (canonicalPatchParameter b) j
      (⟨canonicalPatchParameter b, Joined.refl _⟩,
        ⟨1 / 16, by norm_num, by norm_num [norm_div, Complex.norm_ofNat]⟩)

private theorem canonicalMove_eq (b : B) (z : ℂ) :
    centredSphereMove b (canonicalPatchParameter b) (z : OnePoint ℂ) =
      (z : OnePoint ℂ) := by
  change OnePoint.some (b65x_round _ _ _ z) = OnePoint.some z
  have hzero : (fun j ↦ position (canonicalPatchParameter b).val j - position b j) = 0 := by
    funext j
    exact sub_self _
  rw [b65x_round, hzero, b65x_pushList_zero]

private theorem probe_val (b : B) (j : Fin 20) :
    (probe b j).val =
      (b, ((position b j + (radius b : ℂ) * (1 / 16 : ℂ) : ℂ) : OnePoint ℂ)) := by
  change (b, centredSphereMove b (canonicalPatchParameter b)
    ((position b j + (radius b : ℂ) * (1 / 16 : ℂ) : ℂ) : OnePoint ℂ)) = _
  rw [canonicalMove_eq]

private theorem probe_seam {b : B} (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = b) (ha : a.centre = b) :
    MarkedFullBaseGlobalSheet.projection (seam a (u, probeRoot)) = probe b a.label := by
  apply Subtype.ext
  rw [probe_val]
  have he := congrArg baseMap (patch_attach_of_ne_zero a u probeRoot)
  have hp := centredDisc_base a u hu ha (fillCoordinate probeRoot)
  refine Prod.ext ((congrArg Prod.fst he).symm.trans
    (attachedFibreDisc a u hu (fillCoordinate probeRoot)).property) ?_
  refine (congrArg Prod.snd he).symm.trans (hp.trans ?_)
  change OnePoint.some (position b a.label + (radius b : ℂ) * (1 / 4 : ℂ) ^ 2) = _
  rw [show (1 / 4 : ℂ) ^ 2 = 1 / 16 by norm_num]

private theorem centred_images_eq_of_probe {b : B} (hcover : IsCoveringMap
    MarkedFullBaseGlobalSheet.projection) (a d : Patch)
    (u : pathComponent a.parameter) (v : pathComponent d.parameter)
    (hu : u.val.val = b) (hv : v.val.val = b) (ha : a.centre = b) (hd : d.centre = b)
    (hj : a.label = d.label) (hs : seam a (u, probeRoot) = seam d (v, probeRoot)) :
    attachedFibreDisc a u hu '' halfDisc = attachedFibreDisc d v hv '' halfDisc := by
  let : T2Space Total := compact_total_t2 hcover
  let : PathConnectedSpace PowerDisc.Punctured := punctured_pathConnected
  let S (p : Patch) (w : pathComponent p.parameter) := fun z : PowerDisc.Punctured ↦ seam p (w, z)
  have hS (p : Patch) (w : pathComponent p.parameter) : Continuous (S p w) :=
    (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp p.comparison.continuous))).comp
      (continuous_const.prodMk continuous_id)
  have hproj : MarkedFullBaseGlobalSheet.projection ∘ S a u =
      MarkedFullBaseGlobalSheet.projection ∘ S d v := by
    funext z
    apply Subtype.ext
    have h₁ := congrArg baseMap (patch_attach_of_ne_zero a u z)
    have h₂ := congrArg baseMap (patch_attach_of_ne_zero d v z)
    have hb : (baseMap (patchMap a (u, fillCoordinate z))).2 =
        (baseMap (patchMap d (v, fillCoordinate z))).2 := by
      change (baseMap (attachedFibreDisc a u hu (fillCoordinate z)).val).2 =
        (baseMap (attachedFibreDisc d v hv (fillCoordinate z)).val).2
      rw [centredDisc_base a u hu ha, centredDisc_base d v hv hd, hj]
    exact h₁.symm.trans ((Prod.ext
      ((attachedFibreDisc a u hu (fillCoordinate z)).property.trans
        (attachedFibreDisc d v hv (fillCoordinate z)).property.symm) hb).trans h₂)
  have he := hcover.eq_of_comp_eq (hS a u) (hS d v) hproj probeRoot hs
  have hclosed := isClosed_eq (attachedDisc_continuous a u hu) (attachedDisc_continuous d v hv)
  have hne : {z : PowerDisc.Disc | z.val ≠ 0} ⊆
      {z | attachedFibreDisc a u hu z = attachedFibreDisc d v hv z} := by
    intro z hz
    let w : PowerDisc.Punctured := ⟨z.val, hz, z.property⟩
    apply Subtype.ext
    exact (patch_attach_of_ne_zero a u w).trans
      ((congrArg (fun t ↦ attach (.inl t)) (congrFun he w)).trans
        (patch_attach_of_ne_zero d v w).symm)
  have hmaps : attachedFibreDisc a u hu = attachedFibreDisc d v hv := by
    funext z
    by_cases hz : z.val = 0
    · exact closure_minimal hne hclosed (disc_zero_mem_closure z hz)
    · exact hne hz
  rw [hmaps]

theorem canonicalPatches_finite_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (canonicalPatches b).Finite := by
  classical
  let I := Σ j : Fin 20, MarkedFullBaseGlobalSheet.projection ⁻¹' {probe b j}
  let fibreFinite (j : Fin 20) : Finite (MarkedFullBaseGlobalSheet.projection ⁻¹' {probe b j}) :=
    (fibreSheets_finite hcover h (probe b j)).to_subtype
  let R (i : I) (K : Set (CompactFibre b)) :=
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
      a.centre = b ∧ a.label = i.1 ∧ seam a (u, probeRoot) = i.2.val ∧
        K = attachedFibreDisc a u hu '' halfDisc
  let pick (i : I) := if hi : ∃ K, R i K then Classical.choose hi else ∅
  apply (finite_range pick).subset
  rintro K ⟨a, u, hu, ha, rfl⟩
  let i : I := ⟨a.label, seam a (u, probeRoot), mem_singleton_iff.mpr (probe_seam a u hu ha)⟩
  have hi : ∃ K, R i K := ⟨_, a, u, hu, ha, rfl, rfl, rfl⟩
  refine ⟨i, ?_⟩
  change (if hi : ∃ K, R i K then Classical.choose hi else ∅) = _
  rw [dite_eq_left hi]
  obtain ⟨d, v, hv, hd, hj, hs, hk⟩ := Classical.choose_spec hi
  exact hk.trans (centred_images_eq_of_probe hcover d a v u hv hu hd ha hj hs)

private theorem sheet_in_window_has_patch
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) {b : B} (y : CompactFibre b)
    (w : MarkedFullBaseGlobalSheet.Total) (hyw : y.val = attach (.inl w))
    (j : Fin 20) (x : ℂ) (hx : x ∈ Metric.ball (position b j) (radius b / 4))
    (hbase : (x : OnePoint ℂ) = (baseMap y.val).2) :
    ∃ K ∈ canonicalPatches b, y ∈ K := by
  let R := radius b
  have hR : 0 < R := (powered_positions_separated b).1
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let t : ℂ := (x - position b j) / (R : ℂ)
  have hproj : (MarkedFullBaseGlobalSheet.projection w).val = (b, (x : OnePoint ℂ)) :=
    Prod.ext ((congrArg (fun z ↦ (baseMap z).1) hyw).symm.trans y.property)
      ((congrArg (fun z ↦ (baseMap z).2) hyw).symm.trans hbase.symm)
  have htn : t ≠ 0 := by
    intro he
    have hz : x = position b j := sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hRc)
    exact (MarkedFullBaseGlobalSheet.projection w).property ⟨j, by rw [hproj, hz]⟩
  have ht : ‖t‖ < (1 / 4 : ℝ) := by
    change dist x (position b j) < R / 4 at hx
    rw [dist_eq_norm] at hx
    change ‖(x - position b j) / (R : ℂ)‖ < _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ hR]
    linarith
  let z : PowerDisc.Punctured := ⟨t, htn, ht.trans (by norm_num)⟩
  have hw : MarkedFullBaseGlobalSheet.projection w =
      movingDiscChart b (powered_positions_separated b).1 (powered_positions_separated b).2
        (canonicalPatchParameter b) j (⟨canonicalPatchParameter b, Joined.refl _⟩, z) := by
    apply Subtype.ext
    rw [hproj]
    change (b, (x : OnePoint ℂ)) = (b, centredSphereMove b (canonicalPatchParameter b)
      ((position b j + (R : ℂ) * t : ℂ) : OnePoint ℂ))
    rw [canonicalMove_eq]
    have he : (R : ℂ) * t = x - position b j := by
      change (R : ℂ) * ((x - position b j) / (R : ℂ)) = _
      rw [mul_comm, div_mul_cancel₀ _ hRc]
    rw [he, add_comm (position b j), sub_add_cancel]
  obtain ⟨a, ha, hp, _, hu₀, hs, hw'⟩ := patch_through_marked_sheet hcover h b j z w hw
  let u := (discModelPoint a.sheet).1
  let v := (discModelPoint a.sheet).2
  have hu : u.val.val = b := (congrArg Subtype.val hu₀).trans hp
  refine ⟨_, ⟨a, u, hu, ha, rfl⟩, fillCoordinate v, ?_, ?_⟩
  · change ‖v.val‖ ≤ (1 / 2 : ℝ)
    have hsq : ‖v.val‖ ^ 2 < (1 / 4 : ℝ) := by rw [← norm_pow, hs]; exact ht
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ ‖v.val‖ + 1 / 2 by positivity)]
  · apply Subtype.ext
    exact (patch_attach_of_ne_zero a u v).trans
      ((congrArg (fun r ↦ attach (.inl r)) hw').trans hyw.symm)

private theorem halfDisc_compact : IsCompact halfDisc := by
  have he : Subtype.val '' halfDisc = Metric.closedBall (0 : ℂ) (1 / 2) := by
    ext w
    rw [Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      exact ⟨⟨w, hw.trans_lt (by norm_num)⟩, hw, rfl⟩
  rw [Subtype.isCompact_iff, he]
  exact isCompact_closedBall _ _

private theorem attachedDisc_base_continuous {b : B}
    (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b) :
    Continuous (fun z ↦ (baseMap (attachedFibreDisc a u hu z).val).2) := by
  obtain ⟨E, hE⟩ := centred_base_homeomorph a
  have hcoe : Continuous (fun z : ℂ ↦ (z : OnePoint ℂ)) := OnePoint.continuous_coe
  have hcoord : Continuous (fun z : PowerDisc.Disc ↦
      ((position a.centre a.label + (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ)) :=
    hcoe.comp (continuous_const.add (continuous_const.mul (continuous_subtype_val.pow 2)))
  have he : (fun z ↦ (baseMap (attachedFibreDisc a u hu z).val).2) =
      fun z ↦ (E (u.val, ((position a.centre a.label +
        (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ))).2 := by
    funext z
    rw [hE]
    exact congrArg Prod.snd (MarkedCompactTotalProofs.baseMap_patchMap a (u, z))
  rw [he]
  exact continuous_snd.comp (E.continuous.comp (continuous_const.prodMk hcoord))

theorem canonicalPatches_cover_compl_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    ∀ y ∉ regularRegion b, ∃ K ∈ canonicalPatches b, y ∈ K := by
  intro y hy
  have sheetCase (w : MarkedFullBaseGlobalSheet.Total) (hw : y.val = attach (.inl w)) :
      ∃ K ∈ canonicalPatches b, y ∈ K := by
    have hs : (baseMap y.val).2 ∈ ⋃ j, branchWindow b j := not_not.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    obtain ⟨x, hx, hbase⟩ := hj
    exact sheet_in_window_has_patch hcover h y w hw j x hx hbase
  obtain ⟨r, hr⟩ := Quotient.mk_surjective y.val
  cases r with
  | inl w => exact sheetCase w hr.symm
  | inr a' =>
    obtain ⟨a, u, z⟩ := a'
    by_cases hz : z.val = 0
    · have hu : u.val.val = b :=
        (congrArg Prod.fst (patch_zero_baseMap a u z hz)).symm.trans
          ((congrArg (fun v ↦ (baseMap v).1) hr).trans y.property)
      let f := attachedFibreDisc a u hu
      let V := ⋃ K ∈ canonicalPatches b, K
      let : T2Space Total := compact_total_t2 hcover
      have hV : IsClosed V := ((canonicalPatches_finite_aux hcover h b).isCompact_biUnion (by
        rintro K ⟨d, v, hv, _, rfl⟩
        exact halfDisc_compact.image (attachedDisc_continuous d v hv))).isClosed
      let O := (fun w ↦ (baseMap (f w).val).2) ⁻¹' branchWindow b a.label
      have hO : IsOpen O := (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).preimage
        (attachedDisc_base_continuous a u hu)
      have hzO : z ∈ O := by
        change (baseMap (patchMap a (u, z))).2 ∈ branchWindow b a.label
        rw [patch_zero_baseMap a u z hz, hu]
        exact ⟨_, Metric.mem_ball_self (div_pos (powered_positions_separated b).1
          (by norm_num)), rfl⟩
      have hnear : z ∈ closure ({w : PowerDisc.Disc | w.val ≠ 0} ∩ O) := by
        have hne := disc_zero_mem_closure z hz
        rw [mem_closure_iff_frequently] at hne ⊢
        exact (hne.and_eventually (hO.mem_nhds hzO)).mono fun w hw ↦ hw
      have hsubset : {w : PowerDisc.Disc | w.val ≠ 0} ∩ O ⊆ f ⁻¹' V := by
        rintro w ⟨hn, hw⟩
        obtain ⟨x, hx, he⟩ := hw
        let v : PowerDisc.Punctured := ⟨w.val, hn, w.property⟩
        obtain ⟨K, hK, hmem⟩ := sheet_in_window_has_patch hcover h (f w)
          (seam a (u, v)) (patch_attach_of_ne_zero a u v) a.label x hx he
        exact mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨hK, hmem⟩⟩
      have hmem := closure_minimal hsubset (hV.preimage (attachedDisc_continuous a u hu)) hnear
      have he : f z = y := Subtype.ext hr
      change f z ∈ V at hmem
      rw [he] at hmem
      obtain ⟨K, hK⟩ := mem_iUnion.mp hmem
      obtain ⟨hK, hyK⟩ := mem_iUnion.mp hK
      exact ⟨K, hK, hyK⟩
    · let v : PowerDisc.Punctured := ⟨z.val, hz, z.property⟩
      exact sheetCase (seam a (u, v)) (hr.symm.trans (patch_attach_of_ne_zero a u v))

#print axioms regularRegion_isCompact_aux
#print axioms canonicalPatches_finite_aux
#print axioms canonicalPatches_cover_compl_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches
