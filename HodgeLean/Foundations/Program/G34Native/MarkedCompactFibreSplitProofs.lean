module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreDefs

import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraph
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs

import HodgeLean.Foundations.Program.HurwitzPrymCovSphere
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreChart
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorff
import HodgeLean.Foundations.Program.G34Native.CompactFibrePatchPremises
import HodgeLean.Foundations.Library.Hurwitz.CompactFibreOfFinitePatches

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17

namespace MarkedCompactFibreSplitProofs

set_option maxHeartbeats 400000 in
/-- An attached patch centre is in the second projection of the closed endpoint graph.
Source: vertical orbit exhaustion and compactness of the printed curve. -/
theorem attachedCentre_mem_closedGraph_image
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (a : Patch) (u : pathComponent a.parameter)
    (z₀ : PowerDisc.Disc) (hz₀ : z₀.val = 0)
    (hy : (baseMap (patchMap a (u, z₀))).1 = u.val.val) :
    (⟨patchMap a (u, z₀), hy⟩ : CompactFibre u.val.val) ∈
      Prod.snd '' closure (printedFibrePathGraph h u.val.val) := by
  let G := printedFibrePathGraph h u.val.val
  let f (z : PowerDisc.Disc) : CompactFibre u.val.val :=
    ⟨patchMap a (u, z), congrArg Prod.fst (MarkedCompactTotalProofs.baseMap_patchMap a (u, z))⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_coinduced_rng.comp
      (continuous_inr.comp ((continuous_sigmaMk (i := a)).comp
        (continuous_const.prodMk continuous_id)))
  have hc : IsClosed (Prod.snd '' closure G) :=
    isClosedMap_snd_of_compactSpace _ isClosed_closure
  have hz : z₀ ∈ closure {z : PowerDisc.Disc | z.val ≠ 0} := by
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
  have hs : {z : PowerDisc.Disc | z.val ≠ 0} ⊆ f ⁻¹' (Prod.snd '' closure G) := by
    intro z hn
    let w : PowerDisc.Punctured := ⟨z.val, hn, z.property⟩
    let y := seam a (u, w)
    have hseam : attach (.inl y) = patchMap a (u, z) := by
      apply Quotient.sound
      change pointLabel (.inl y) = pointLabel (.inr ⟨a, u, z⟩)
      simp only [pointLabel, dite_eq_right hn]
      rfl
    let q := MarkedFullBaseGlobalSheet.projection y
    have hparam : q.val.1 = u.val.val :=
      (congrArg (fun v ↦ (baseMap v).1) hseam).trans (f z).property
    have hregular : q.val.2 ∉ range (centreCover u.val.val).branch := by
      rintro ⟨j, hj⟩
      exact q.property ⟨j, by
        rw [hparam, ← MarkedFullBaseGlobalSheet.centre_branch]
        exact hj⟩
    let b₀ : (centreCover u.val.val).puncturedBase := ⟨q.val.2, hregular⟩
    have hproj : q = MarkedFullBaseGlobalSheet.includeCentre u.val.val b₀ :=
      Subtype.ext (Prod.ext hparam rfl)
    obtain ⟨p, hp⟩ := vertical_orbit_exhaustion_aux hcover u.val.val b₀ y hproj
    let x := ((centreCover u.val.val).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      p (Classical.choose (h u.val.val))).val.val
    have hgraph : (x, f z) ∈ G :=
      ⟨b₀, p, rfl, hseam.symm.trans (congrArg (fun v ↦ attach (.inl v)) hp.symm)⟩
    exact ⟨(x, f z), subset_closure hgraph, rfl⟩
  exact closure_minimal hs (hc.preimage hf) hz

#print axioms attachedCentre_mem_closedGraph_image

end MarkedCompactFibreSplitProofs

theorem vertical_centre_graph_exists_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ x : (centreCover b).C, (centreCover b).map x = (centreCover b).branch j →
      ∃ y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 = (centreCover b).branch j →
      ∃ x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) := by
  constructor
  · intro x hx
    obtain ⟨a, u, hu, _, hm⟩ := printed_centre_mem_local_graph_closure hcover h b j x hx
    let f : (centreCover b).C × PowerDisc.Disc → (centreCover b).C × CompactFibre b :=
      fun p ↦ (p.1, attachedFibreDisc a u hu p.2)
    have hf : Continuous f := by
      apply continuous_fst.prodMk
      apply Continuous.subtype_mk
      exact continuous_coinduced_rng.comp
        (continuous_inr.comp ((continuous_sigmaMk (i := a)).comp
          (continuous_const.prodMk continuous_snd)))
    have hmapped : MapsTo f
        {p : (centreCover b).C × PowerDisc.Disc |
          p.2.val ≠ 0 ∧ (p.1, attachedFibreDisc a u hu p.2) ∈ printedFibrePathGraph h b}
        (printedFibrePathGraph h b) :=
      fun _ hp ↦ (Set.mem_ofPred_eq.mp hp).2
    exact ⟨_, hmapped.closure hf hm⟩
  · rintro ⟨y, hy⟩ hj
    revert hy hj
    have notSheet (s : MarkedFullBaseGlobalSheet.Total)
        (hb : (baseMap (attach (.inl s))).1 = b)
        (hs : (baseMap (attach (.inl s))).2 = (centreCover b).branch j) : False := by
      have hp : (MarkedFullBaseGlobalSheet.projection s).val.1 = b := hb
      exact (MarkedFullBaseGlobalSheet.projection s).property ⟨j, by
        rw [hp, ← MarkedFullBaseGlobalSheet.centre_branch]
        exact hs.symm⟩
    refine Quotient.inductionOn y ?_
    rintro (s | ⟨a, u, z⟩) hy hj
    · exact (notSheet s hy hj).elim
    · by_cases hz : z.val = 0
      · have hu : u.val.val = b :=
          (congrArg Prod.fst (MarkedCompactTotalProofs.baseMap_patchMap a (u, z))).symm.trans hy
        subst hu
        obtain ⟨⟨x, y⟩, hm, he⟩ :=
          MarkedCompactFibreSplitProofs.attachedCentre_mem_closedGraph_image hcover h a u z hz
            (congrArg Prod.fst (MarkedCompactTotalProofs.baseMap_patchMap a (u, z)))
        exact ⟨x, he ▸ hm⟩
      · let w : PowerDisc.Punctured := ⟨z.val, hz, z.property⟩
        have he : patchMap a (u, z) = attach (.inl (seam a (u, w))) := by
          apply Quotient.sound
          change pointLabel (.inr ⟨a, u, z⟩) = pointLabel (.inl (seam a (u, w)))
          simp only [pointLabel, dite_eq_right hz]
          rfl
        have hb : ((baseMap (attach (.inl (seam a (u, w))))).1 : B) = b :=
          (congrArg (fun t ↦ (baseMap t).1) he).symm.trans hy
        have hs : (baseMap (attach (.inl (seam a (u, w))))).2 = (centreCover b).branch j :=
          (congrArg (fun t ↦ (baseMap t).2) he).symm.trans hj
        exact (notSheet (seam a (u, w)) hb hs).elim

set_option maxHeartbeats 400000 in
theorem vertical_centre_graph_single_valued_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ (x : (centreCover b).C), (centreCover b).map x = (centreCover b).branch j →
      ∀ (y₁ y₂ : CompactFibre b), (x, y₁) ∈ closure (printedFibrePathGraph h b) →
        (x, y₂) ∈ closure (printedFibrePathGraph h b) → y₁ = y₂) ∧
    (∀ (y : CompactFibre b), (baseMap y.val).2 = (centreCover b).branch j →
      ∀ (x₁ x₂ : (centreCover b).C), (x₁, y) ∈ closure (printedFibrePathGraph h b) →
        (x₂, y) ∈ closure (printedFibrePathGraph h b) → x₁ = x₂) := by
  let D := centreCover b
  let G := printedFibrePathGraph h b
  letI : T2Space Total := compact_total_t2 hcover
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  have hmap : Continuous D.map := D.holomorphic_map.continuous
  have hbase : Continuous (fun y : CompactFibre b ↦ (baseMap y.val).2) :=
    continuous_snd.comp (compact_total_continuous_aux.comp continuous_subtype_val)
  have hcoords {x : D.C} {y : CompactFibre b} (hm : (x, y) ∈ G) :
      ∃ s : D.puncturedBase, D.map x = s.val ∧ (baseMap y.val).2 = s.val := by
    obtain ⟨s, p, hx, hy⟩ := hm
    let v := D.puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy p
      (Classical.choose (h b))
    exact ⟨s, (congrArg D.map hx).trans (congrArg Subtype.val
      (show D.puncturedMap v.val = s from v.property)),
      congrArg (fun t ↦ (baseMap t).2) hy⟩
  have hsame {x : D.C} {y : CompactFibre b} (hm : (x, y) ∈ closure G) :
      D.map x = (baseMap y.val).2 := by
    have hc : IsClosed {p : D.C × CompactFibre b | D.map p.1 = (baseMap p.2.val).2} :=
      isClosed_eq (hmap.comp continuous_fst) (hbase.comp continuous_snd)
    apply closure_minimal _ hc hm
    intro p hp
    obtain ⟨_, hx, hy⟩ := hcoords hp
    exact hx.trans hy.symm
  obtain ⟨hleft, hright⟩ := punctured_fibre_path_graph_unique hcover h b
  have hforward (x : D.C) (hx : D.map x = D.branch j)
      (e : OpenPartialHomeomorph D.C (CompactFibre b)) (he : x ∈ e.source)
      (hchart : ∀ x' ∈ e.source, x' ≠ x →
        D.map x' ∉ range D.branch ∧ (x', e x') ∈ G)
      (y : CompactFibre b) (hxy : (x, y) ∈ closure G) : e x = y := by
    let i : e.source × CompactFibre b → D.C × CompactFibre b :=
      fun p ↦ (p.1.val, p.2)
    have hi : IsOpenEmbedding i :=
      e.open_source.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have hm : (⟨x, he⟩, y) ∈ closure (i ⁻¹' G) := by
      rw [← hi.isOpenMap.preimage_closure_eq_closure_preimage hi.continuous]
      exact hxy
    have hc : IsClosed {p : e.source × CompactFibre b | e p.1.val = p.2} :=
      isClosed_eq (e.continuousOn.domRestrict.comp continuous_fst) continuous_snd
    apply closure_minimal _ hc hm
    rintro ⟨w, v⟩ hw
    obtain ⟨s, hs, _⟩ := hcoords hw
    have hn : w.val ≠ x := fun heq ↦ s.property ⟨j, hx.symm.trans
      ((congrArg D.map heq).symm.trans hs)⟩
    obtain ⟨_, _, huniq⟩ := hleft w.val (hchart w.val w.property hn).1
    exact (huniq _ (hchart w.val w.property hn).2).trans (huniq _ hw).symm
  constructor
  · intro x hx y₁ y₂ h₁ h₂
    obtain ⟨_, _, _, e, _, he, _, hchart⟩ := printed_centre_matched_chart hcover h b j x hx
    exact (hforward x hx e he hchart y₁ h₁).symm.trans (hforward x hx e he hchart y₂ h₂)
  · intro y hy x₁ x₂ h₁ h₂
    have hx : D.map x₁ = D.branch j := (hsame h₁).trans hy
    obtain ⟨_, _, _, e, _, he, _, hchart⟩ := printed_centre_matched_chart hcover h b j x₁ hx
    have heq : e x₁ = y := hforward x₁ hx e he hchart y h₁
    have hyt : y ∈ e.target := heq ▸ e.map_source he
    let i : D.C × e.target → D.C × CompactFibre b :=
      fun p ↦ (p.1, p.2.val)
    have hi : IsOpenEmbedding i :=
      IsOpenEmbedding.id.prodMap e.open_target.isOpenEmbedding_subtypeVal
    have hm : (x₂, ⟨y, hyt⟩) ∈ closure (i ⁻¹' G) := by
      rw [← hi.isOpenMap.preimage_closure_eq_closure_preimage hi.continuous]
      exact h₂
    have hc : IsClosed {p : D.C × e.target | e.symm p.2.val = p.1} :=
      isClosed_eq (e.symm.continuousOn.domRestrict.comp continuous_snd) continuous_fst
    have hsub : i ⁻¹' G ⊆ {p : D.C × e.target | e.symm p.2.val = p.1} := by
      rintro ⟨w, v⟩ hw
      obtain ⟨s, _, hs⟩ := hcoords hw
      have hreg : (baseMap v.val.val).2 ∉ range D.branch := fun hm ↦ s.property (hs ▸ hm)
      have hn : e.symm v.val ≠ x₁ := by
        intro he'
        have hv : v.val = y := (e.right_inv v.property).symm.trans
          ((congrArg (fun t ↦ e t) he').trans heq)
        exact hreg ⟨j, hy.symm.trans (congrArg (fun t : CompactFibre b ↦ (baseMap t.val).2) hv).symm⟩
      have hlocal := (hchart _ (e.map_target v.property) hn).2
      rw [e.right_inv v.property] at hlocal
      obtain ⟨_, _, huniq⟩ := hright v.val hreg
      exact (huniq _ hlocal).trans (huniq _ hw).symm
    exact ((congrArg (fun t ↦ e.symm t) heq).symm.trans (e.left_inv he)).symm.trans
      (closure_minimal hsub hc hm)

theorem punctured_fibre_closed_graph_unique_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x : (centreCover b).C, (centreCover b).map x ∉ Set.range (centreCover b).branch →
      ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 ∉ Set.range (centreCover b).branch →
      ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) := by
  obtain ⟨hleft, hright⟩ := punctured_fibre_path_graph_unique hcover h b
  constructor
  · intro x hx
    obtain ⟨y, hy, huniq⟩ := hleft x hx
    exact ⟨y, subset_closure hy, fun z hz ↦
      huniq z ((punctured_fibre_mem_closure_iff_path_graph hcover h b x z (Or.inl hx)).mp hz)⟩
  · intro y hy
    obtain ⟨x, hx, huniq⟩ := hright y hy
    exact ⟨x, subset_closure hx, fun z hz ↦
      huniq z ((punctured_fibre_mem_closure_iff_path_graph hcover h b z y (Or.inr hy)).mp hz)⟩

theorem printed_compact_fibre_continuous_of_graph_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (hgraph : ∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y) :
    Continuous (printedCompactFibreMap h b) := by
  letI : CompactSpace (CompactFibre b) :=
    CompactFibreOfFinitePatches.compactFibre_compactSpace_of_canonical_patches b
      (CompactFibreOfFinitePatches.regularRegion_isCompact hcover h b)
      (CompactFibreOfFinitePatches.canonicalPatches_finite hcover h b)
      (CompactFibreOfFinitePatches.canonicalPatches_cover_compl hcover h b)
  apply continuous_iff_isClosed.mpr
  intro s hs
  have hc : IsClosed (closure (printedFibrePathGraph h b) ∩ Prod.snd ⁻¹' s) :=
    isClosed_closure.inter (hs.preimage continuous_snd)
  have he : printedCompactFibreMap h b ⁻¹' s =
      Prod.fst '' (closure (printedFibrePathGraph h b) ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, printedCompactFibreMap h b x), ⟨(hgraph _ _).mpr rfl, hx⟩, rfl⟩
    · rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
      exact ((hgraph _ _).mp hw).symm ▸ hy
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

#print axioms vertical_centre_graph_single_valued_aux
#print axioms printed_compact_fibre_continuous_of_graph_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
