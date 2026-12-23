module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartContinuationDefs
import HodgeLean.Foundations.Library.Families.CompactChartTransport
import Mathlib.Topology.Subpath
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.CompactChartContinuation

/-- Applying singular H₁ to the composite fibre move gives the chart-by-chart transport.
Source: b6m_H1Equiv_trans_aux and CompactChartWalk.chartWalkH1Transport. -/
theorem fibreMove_H1_eq_chartWalkH1Transport
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    {b c : B} (walk : CompactChartWalk π b c) :
    b6m_H1Equiv (fibreMove walk) = walk.chartWalkH1Transport := by
  induction walk with
  | nil b => exact b6m_H1Equiv_refl_aux _
  | @step U F instF hF chart b c d segment tail ih =>
      change b6m_H1Equiv (((chart.fibreCoordinate b).trans
        (chart.fibreCoordinate c).symm).trans (fibreMove tail)) =
          (chart.geometricH1Transport b c).trans tail.chartWalkH1Transport
      rw [← b6m_H1Equiv_trans_aux, ih, ← b6m_H1Equiv_trans_aux,
        ← b6m_H1Equiv_symm_aux]
      rfl

/-- Transport along parametrized paths, with composition and agreement with chart coordinates.
Source: Hatcher, Algebraic Topology, §§1.2 and 2.1. -/
structure ChartPathTransport {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (π : X → B) where
  transport : ∀ {b c : B}, Path b c →
    b6m_H1 {x : X // π x = b} ≃ₗ[ℤ] b6m_H1 {x : X // π x = c}
  refl : ∀ b, transport (Path.refl b) = LinearEquiv.refl ℤ _
  trans : ∀ {b c d : B} (p : Path b c) (q : Path c d),
    transport (p.trans q) = (transport p).trans (transport q)
  chart : ∀ {U : Set B} {F : Type} [TopologicalSpace F] [CompactSpace F]
    (product : CompactFamilyChart π U F) {b c : U} (segment : Path b c),
    transport (segment.map (f := Subtype.val) continuous_subtype_val) =
      product.geometricH1Transport b c

section

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}

/-- Integral first homology equivalences between the literal endpoint fibres.
Source: ChartPathTransport.transport. -/
abbrev ChartPathTransportBetween (b c : B) :=
  b6m_H1 {x : X // π x = b} ≃ₗ[ℤ] b6m_H1 {x : X // π x = c}

/-- The endpoint map obtained by recursively splitting a parametrized path at its midpoint.
Source: Hatcher, Algebraic Topology, §1.2, subdivision of paths. -/
inductive ChartPathTransportGraph :
    {b c : B} → Path b c → ChartPathTransportBetween (π := π) b c → Prop
  | refl (b : B) : ChartPathTransportGraph (Path.refl b) (LinearEquiv.refl ℤ _)
  | chart {U : Set B} {F : Type} [TopologicalSpace F] [CompactSpace F]
      (product : CompactFamilyChart π U F) {b c : U} (segment : Path b c) :
      ChartPathTransportGraph (segment.map (f := Subtype.val) continuous_subtype_val)
        (product.geometricH1Transport b c)
  | trans {b c d : B} {p : Path b c} {q : Path c d}
      {e : ChartPathTransportBetween (π := π) b c} {f : ChartPathTransportBetween (π := π) c d} :
      ChartPathTransportGraph p e → ChartPathTransportGraph q f →
        ChartPathTransportGraph (p.trans q) (e.trans f)

example (b : B) :
    ChartPathTransportGraph (π := π) (Path.refl b) (LinearEquiv.refl ℤ _) :=
  .refl b

private def halfParameter : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private theorem subpath_trans_midpoint {b c : B} (p : Path b c) (s t : unitInterval) :
    let m := Set.Icc.convexComb s t halfParameter
    (p.subpath s m).trans (p.subpath m t) = p.subpath s t := by
  dsimp only
  apply Path.ext
  funext u
  rw [Path.trans_apply]
  split_ifs <;> apply congrArg p <;> apply Subtype.ext <;>
    simp only [Set.Icc.coe_convexComb, halfParameter] <;> ring

theorem chartPathTransportGraph_exists_aux (localProducts : HasOpenProducts π)
    {b c : B} (p : Path b c) :
    ∃ e, ChartPathTransportGraph (π := π) p e := by
  classical
  choose U F topology compact isOpenU memU chart using localProducts
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x ↦ (isOpenU x).preimage p.continuous)
    (fun t _ ↦ Set.mem_iUnion.mpr ⟨p t, memU (p t)⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have subdivide (k : ℕ) (s t : unitInterval) (hst : s ≤ t)
      (width : (t : ℝ) - s ≤ ((1 / 2 : ℝ) ^ n) * 2 ^ k) :
      ∃ e, ChartPathTransportGraph (π := π) (p.subpath s t) e := by
    induction k generalizing s t with
    | zero =>
        -- The base interval has width at most the Lebesgue number.
        obtain ⟨x, hx⟩ := hball s (Set.mem_univ s)
        let q := p.subpath s t
        have inside (u : unitInterval) : q u ∈ U x := by
          have hu : q u ∈ Set.range (p.subpath s t) := ⟨u, rfl⟩
          rw [Path.range_subpath_of_le p s t hst] at hu
          obtain ⟨v, hv, hvq⟩ := hu
          rw [← hvq]
          apply hx
          rw [Metric.mem_ball]
          change |(v : ℝ) - (s : ℝ)| < δ
          rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (v : ℝ) from hv.1))]
          rw [pow_zero, mul_one] at width
          have hv_le : (v : ℝ) ≤ (t : ℝ) := hv.2
          exact lt_of_le_of_lt (sub_le_sub_right hv_le (s : ℝ)) (width.trans_lt hn)
        let segment : Path (⟨p s, q.source ▸ inside 0⟩ : U x)
            (⟨p t, q.target ▸ inside 1⟩ : U x) :=
          { toFun := fun u ↦ ⟨q u, inside u⟩
            continuous_toFun := q.continuous.subtype_mk _
            source' := Subtype.ext q.source
            target' := Subtype.ext q.target }
        let _ := topology x
        let _ := compact x
        have hq : segment.map continuous_subtype_val = q := by
          apply Path.ext
          funext u
          rfl
        change ∃ e, ChartPathTransportGraph (π := π) q e
        rw [← hq]
        exact ⟨_, .chart (chart x).some segment⟩
    | succ k ih =>
        let m := Set.Icc.convexComb s t halfParameter
        have hm : (m : ℝ) = ((s : ℝ) + t) / 2 := by
          change (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * t = _
          ring
        have left : s ≤ m := Set.Icc.le_convexComb hst halfParameter
        have right : m ≤ t := Set.Icc.convexComb_le hst halfParameter
        rw [pow_succ, ← mul_assoc] at width
        obtain ⟨e, he⟩ := ih s m left (by linarith)
        obtain ⟨f, hf⟩ := ih m t right (by linarith)
        refine ⟨e.trans f, ?_⟩
        rw [← subpath_trans_midpoint p s t]
        exact .trans he hf
  have graphCast {b₁ c₁ b₂ c₂ : B} {r : Path b₁ c₁}
      (hb : b₂ = b₁) (hc : c₂ = c₁)
      (h : ∃ e, ChartPathTransportGraph (π := π) r e) :
      ∃ e, ChartPathTransportGraph (π := π) (r.cast hb hc) e := by
    subst b₂
    subst c₂
    exact h
  have whole := subdivide n 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one) (by
    change (1 : ℝ) - 0 ≤ (1 / 2 : ℝ) ^ n * 2 ^ n
    rw [← mul_pow]
    norm_num)
  have transported := graphCast p.source.symm p.target.symm whole
  have hpath : (p.subpath 0 1).cast p.source.symm p.target.symm = p := by
    apply Path.ext
    funext u
    change p (Set.Icc.convexComb 0 1 u) = p u
    rw [Set.Icc.convexComb_zero_one]
  exact hpath ▸ transported

#print axioms chartPathTransportGraph_exists_aux

private def firstHalf (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

private def secondHalf (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

private theorem trans_firstHalf {b c d : B} (p : Path b c) (q : Path c d)
    (t : unitInterval) : (p.trans q) (firstHalf t) = p t := by
  rw [Path.trans_apply, dite_eq_left (show (firstHalf t : ℝ) ≤ 1 / 2 from
    by change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2])]
  apply congrArg p
  apply Subtype.ext
  change 2 * ((t : ℝ) / 2) = t
  ring

private theorem trans_secondHalf {b c d : B} (p : Path b c) (q : Path c d)
    (t : unitInterval) : (p.trans q) (secondHalf t) = q t := by
  by_cases ht : t = 0
  · subst t
    have hparam : secondHalf 0 = firstHalf 1 := by
      apply Subtype.ext
      norm_num [secondHalf, firstHalf]
    rw [hparam, trans_firstHalf, p.target, q.source]
  have hpos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1
    (fun h ↦ ht (Subtype.ext h.symm))
  rw [Path.trans_apply, dite_eq_right (show ¬ (secondHalf t : ℝ) ≤ 1 / 2 from
    by change ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2; linarith)]
  apply congrArg q
  apply Subtype.ext
  change 2 * (((t : ℝ) + 1) / 2) - 1 = t
  ring

private theorem graph_in_chart {U : Set B} {F : Type} [TopologicalSpace F] [CompactSpace F]
    (product : CompactFamilyChart π U F) {b c : B} {p : Path b c}
    {e : ChartPathTransportBetween (π := π) b c} (he : ChartPathTransportGraph p e)
    (inside : ∀ t, p t ∈ U) :
    e = product.geometricH1Transport ⟨b, p.source ▸ inside 0⟩ ⟨c, p.target ▸ inside 1⟩ := by
  induction he with
  | refl b =>
      simp [CompactFamilyChart.geometricH1Transport]
  | @chart V G _ _ other b c segment =>
      let room (t : unitInterval) : (segment t).val ∈ U ∩ V :=
        ⟨inside t, (segment t).property⟩
      let overlap : Path (⟨b.val, segment.source ▸ room 0⟩ : ↥(U ∩ V))
          ⟨c.val, segment.target ▸ room 1⟩ :=
        { toFun := fun t ↦ ⟨(segment t).val, room t⟩
          continuous_toFun := (continuous_subtype_val.comp segment.continuous).subtype_mk _
          source' := Subtype.ext (congrArg (fun a : V ↦ (a : B)) segment.source)
          target' := Subtype.ext (congrArg (fun a : V ↦ (a : B)) segment.target) }
      exact (geometricH1Transport_eq_on_overlap product other overlap).symm
  | @trans b c d p q e f _ _ ihp ihq =>
      have hp (t : unitInterval) : p t ∈ U := by
        rw [← trans_firstHalf p q t]
        exact inside _
      have hq (t : unitInterval) : q t ∈ U := by
        rw [← trans_secondHalf p q t]
        exact inside _
      rw [ihp hp, ihq hq]
      apply LinearEquiv.ext
      intro v
      simp only [CompactFamilyChart.geometricH1Transport, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply]

private theorem graph_constant {b c : B} {p : Path b c}
    {e : ChartPathTransportBetween (π := π) b c} (he : ChartPathTransportGraph p e)
    (h : b = c) (constant : ∀ t, p t = b) :
    e = h ▸ LinearEquiv.refl ℤ _ := by
  induction he with
  | refl b => rfl
  | @chart U F _ _ product b c segment =>
      have hbc : b = c := Subtype.ext h
      subst c
      simp [CompactFamilyChart.geometricH1Transport]
  | @trans b c d p q e f _ _ ihp ihq =>
      have hp (t : unitInterval) : p t = b := (trans_firstHalf p q t).symm.trans (constant _)
      have hbc : b = c := (hp 1).symm.trans p.target
      subst c
      subst d
      have hq (t : unitInterval) : q t = b := (trans_secondHalf p q t).symm.trans (constant _)
      rw [ihp rfl hp, ihq rfl hq]
      simp

theorem chartPathTransportGraph_unique_aux {b c : B} {p : Path b c}
    {e f : ChartPathTransportBetween (π := π) b c}
    (he : ChartPathTransportGraph p e) (hf : ChartPathTransportGraph p f) : e = f := by
  revert f
  induction he with
  | refl b =>
      intro f hf
      exact (graph_constant hf rfl (fun _ ↦ rfl)).symm
  | @chart U F _ _ product b c segment =>
      intro f hf
      exact (graph_in_chart product hf (fun t ↦ (segment t).property)).symm
  | @trans b c d p q e f hpGraph hqGraph ihp ihq =>
      intro g hg
      have compare {b' d' : B} {r : Path b' d'}
          {g' : ChartPathTransportBetween (π := π) b' d'}
          (hg' : ChartPathTransportGraph r g') :
          ∀ (hb : b' = b) (hd : d' = d),
            r.cast hb.symm hd.symm = p.trans q → (hb ▸ hd ▸ g') = e.trans f := by
        cases hg' with
        | refl x =>
            intro hb hd eqPath
            subst b
            subst d
            change LinearEquiv.refl ℤ _ = e.trans f
            apply (graph_constant (.trans hpGraph hqGraph) rfl ?_).symm
            intro t
            rw [← eqPath]
            rfl
        | @chart V G _ _ other x y segment =>
            intro hb hd eqPath
            subst b
            subst d
            have inside (t : unitInterval) : (p.trans q) t ∈ V := by
              rw [← eqPath]
              exact (segment t).property
            exact (graph_in_chart other (.trans hpGraph hqGraph) inside).symm
        | @trans x y z r s a k hr hs =>
            intro hb hd eqPath
            subst b
            subst d
            have hm : y = c := by
              have hv := congrArg (fun path : Path _ _ ↦ path (firstHalf 1)) eqPath
              change (r.trans s) (firstHalf 1) = (p.trans q) (firstHalf 1) at hv
              rw [trans_firstHalf, trans_firstHalf, r.target, p.target] at hv
              exact hv
            subst y
            have hrp : r = p := by
              apply Path.ext
              funext t
              rw [← trans_firstHalf r s t, ← trans_firstHalf p q t]
              exact congrArg (fun path : Path _ _ ↦ path (firstHalf t)) eqPath
            have hsq : s = q := by
              apply Path.ext
              funext t
              rw [← trans_secondHalf r s t, ← trans_secondHalf p q t]
              exact congrArg (fun path : Path _ _ ↦ path (secondHalf t)) eqPath
            subst r
            subst s
            rw [← ihp hr, ← ihq hs]
      exact (compare hg rfl rfl rfl).symm

#print axioms chartPathTransportGraph_unique_aux

end

theorem openChartPathTransport_exists_aux
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (localProducts : HasOpenProducts π) : Nonempty (ChartPathTransport π) := by
  let chooseTransport {b c : B} (p : Path b c) :=
    Classical.choose (chartPathTransportGraph_exists_aux localProducts p)
  have chosenGraph {b c : B} (p : Path b c) :
      ChartPathTransportGraph p (chooseTransport p) :=
    Classical.choose_spec (chartPathTransportGraph_exists_aux localProducts p)
  exact ⟨{ transport := fun p ↦ chooseTransport p
           refl := fun b ↦ chartPathTransportGraph_unique_aux (chosenGraph _) (.refl b)
           trans := fun p q ↦ chartPathTransportGraph_unique_aux (chosenGraph _)
             (.trans (chosenGraph p) (chosenGraph q))
           chart := by
             intro U F topology compact product b c segment
             exact chartPathTransportGraph_unique_aux
               (chosenGraph (segment.map (f := Subtype.val) continuous_subtype_val))
               (.chart product segment) }⟩

#print axioms openChartPathTransport_exists_aux

private theorem transport_eq_of_chart_range
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (localProducts : HasOpenProducts π) (T : ChartPathTransport π)
    {U : Set B} {F : Type} [TopologicalSpace F] [CompactSpace F]
    (product : CompactFamilyChart π U F) {b c : B} (p : Path b c)
    (inside : ∀ t, p t ∈ U) :
    T.transport p =
      product.geometricH1Transport ⟨b, p.source ▸ inside 0⟩ ⟨c, p.target ▸ inside 1⟩ := by
  obtain ⟨e, he⟩ := chartPathTransportGraph_exists_aux localProducts p
  have agrees {b c : B} {r : Path b c} {f : ChartPathTransportBetween (π := π) b c}
      (hf : ChartPathTransportGraph r f) : T.transport r = f := by
    induction hf with
    | refl => exact T.refl _
    | chart chart segment => exact T.chart chart segment
    | trans _ _ ih₁ ih₂ => rw [T.trans, ih₁, ih₂]
  exact (agrees he).trans (graph_in_chart product he inside)

private def squareIntervalPath {B : Type} [TopologicalSpace B]
    (f : C(unitInterval, B)) (s t : unitInterval) : Path (f s) (f t) where
  toFun u := f (Set.Icc.convexComb s t u)
  continuous_toFun := f.continuous.comp (Set.Icc.continuous_convexComb s t)
  source' := by rw [Set.Icc.convexComb_zero]
  target' := by rw [Set.Icc.convexComb_one]

private theorem squareIntervalPath_midpoint {B : Type} [TopologicalSpace B]
    (f : C(unitInterval, B)) (s t : unitInterval) :
    let m := Set.Icc.convexComb s t halfParameter
    (squareIntervalPath f s m).trans (squareIntervalPath f m t) =
      squareIntervalPath f s t := by
  dsimp only
  apply Path.ext
  funext u
  rw [Path.trans_apply]
  split_ifs <;> apply congrArg f <;> apply Subtype.ext <;>
    simp only [Set.Icc.coe_convexComb, halfParameter] <;> ring

set_option maxHeartbeats 400000 in
theorem openChartPathTransport_homotopic_aux
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (localProducts : HasOpenProducts π) (T : ChartPathTransport π)
    {b c : B} (p q : Path b c)
    (samePath : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q) :
    T.transport p = T.transport q := by
  classical
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp samePath
  have products := localProducts
  choose U F topology compact isOpenU memU chart using localProducts
  -- This is the dyadic variant of Mathlib's
  -- exists_monotone_Icc_subset_open_cover_unitInterval_prod_self. Midpoint cuts
  -- give literal equality of the concatenated paths, needed for T.trans here.
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x ↦ (isOpenU x).preimage H.continuous)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨H z, memU (H z)⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let ε := (1 / 2 : ℝ) ^ n
  let row (a : unitInterval) : C(unitInterval, B) :=
    ⟨fun t ↦ H (a, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let col (t : unitInterval) : C(unitInterval, B) :=
    ⟨fun a ↦ H (a, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let R (a s t : unitInterval) := T.transport (squareIntervalPath (row a) s t)
  let C (t a b : unitInterval) := T.transport (squareIntervalPath (col t) a b)
  have rowSplit (a s t : unitInterval) :
      let m := Set.Icc.convexComb s t halfParameter
      R a s t = (R a s m).trans (R a m t) := by
    dsimp only [R]
    rw [← squareIntervalPath_midpoint, T.trans]
  have colSplit (t a b : unitInterval) :
      let m := Set.Icc.convexComb a b halfParameter
      C t a b = (C t a m).trans (C t m b) := by
    dsimp only [C]
    rw [← squareIntervalPath_midpoint, T.trans]
  have intervalBound (s t u : unitInterval) (hst : s ≤ t) :
      dist (Set.Icc.convexComb s t u) s ≤ (t : ℝ) - s := by
    have hlo : (s : ℝ) ≤ (Set.Icc.convexComb s t u : ℝ) := Set.Icc.le_convexComb hst u
    have hhi : (Set.Icc.convexComb s t u : ℝ) ≤ (t : ℝ) := Set.Icc.convexComb_le hst u
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact sub_le_sub_right hhi _
  have midpointBounds (s t : unitInterval) (m : unitInterval)
      (hm : m = Set.Icc.convexComb s t halfParameter) (w : ℝ)
      (hw : (t : ℝ) - s ≤ w * 2) : (m : ℝ) - s ≤ w ∧ (t : ℝ) - m ≤ w := by
    have hm' : (m : ℝ) = (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * t := by
      exact congrArg Subtype.val hm
    constructor <;> linarith
  have cell (a a' s t : unitInterval) (ha : a ≤ a') (hs : s ≤ t)
      (wa : (a' : ℝ) - a ≤ ε) (ws : (t : ℝ) - s ≤ ε) :
      (R a s t).trans (C t a a') = (C s a a').trans (R a' s t) := by
    obtain ⟨x, hx⟩ := hball (a, s) (Set.mem_univ _)
    have inside (u v : unitInterval) (hu : dist u a ≤ ε) (hv : dist v s ≤ ε) :
        H (u, v) ∈ U x := by
      apply hx
      rw [Metric.mem_ball, Prod.dist_eq]
      exact (max_le hu hv).trans_lt hn
    have ha' : dist a' a ≤ ε := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ a' from ha))]
      exact wa
    have ht : dist t s ≤ ε := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs))]
      exact ws
    have self (u : unitInterval) : dist u u ≤ ε := by
      rw [dist_self]
      positivity
    let _ := topology x
    let _ := compact x
    let P := (chart x).some
    have h₁ := transport_eq_of_chart_range products T P (squareIntervalPath (row a) s t)
      (fun u ↦ inside a _ (self _) ((intervalBound s t u hs).trans ws))
    have h₂ := transport_eq_of_chart_range products T P (squareIntervalPath (col t) a a')
      (fun u ↦ inside _ t ((intervalBound a a' u ha).trans wa) ht)
    have h₃ := transport_eq_of_chart_range products T P (squareIntervalPath (col s) a a')
      (fun u ↦ inside _ s ((intervalBound a a' u ha).trans wa) (self _))
    have h₄ := transport_eq_of_chart_range products T P (squareIntervalPath (row a') s t)
      (fun u ↦ inside a' _ ha' ((intervalBound s t u hs).trans ws))
    change (T.transport (squareIntervalPath (row a) s t)).trans
        (T.transport (squareIntervalPath (col t) a a')) =
      (T.transport (squareIntervalPath (col s) a a')).trans
        (T.transport (squareIntervalPath (row a') s t))
    rw [h₁, h₂, h₃, h₄]
    let lowerLeft : U x := ⟨H (a, s), inside a s (self _) (self _)⟩
    let lowerRight : U x := ⟨H (a, t), inside a t (self _) ht⟩
    let upperLeft : U x := ⟨H (a', s), inside a' s ha' (self _)⟩
    let upperRight : U x := ⟨H (a', t), inside a' t ha' ht⟩
    change (P.geometricH1Transport lowerLeft lowerRight).trans
        (P.geometricH1Transport lowerRight upperRight) =
      (P.geometricH1Transport lowerLeft upperLeft).trans
        (P.geometricH1Transport upperLeft upperRight)
    apply LinearEquiv.ext
    intro v
    simp only [CompactFamilyChart.geometricH1Transport, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  have strip (a a' : unitInterval) (ha : a ≤ a') (wa : (a' : ℝ) - a ≤ ε)
      (k : ℕ) (s t : unitInterval) (hs : s ≤ t) (ws : (t : ℝ) - s ≤ ε * 2 ^ k) :
      (R a s t).trans (C t a a') = (C s a a').trans (R a' s t) := by
    induction k generalizing s t with
    | zero =>
        rw [pow_zero, mul_one] at ws
        exact cell a a' s t ha hs wa ws
    | succ k ih =>
        let m := Set.Icc.convexComb s t halfParameter
        rw [pow_succ, ← mul_assoc] at ws
        obtain ⟨wl, wr⟩ := midpointBounds s t m rfl _ ws
        have hl := ih s m (Set.Icc.le_convexComb hs _) wl
        have hr := ih m t (Set.Icc.convexComb_le hs _) wr
        rw [rowSplit a s t, rowSplit a' s t, LinearEquiv.trans_assoc, hr,
          ← LinearEquiv.trans_assoc, hl, LinearEquiv.trans_assoc]
  have whole (s t : unitInterval) (hs : s ≤ t) (ws : (t : ℝ) - s ≤ ε * 2 ^ n)
      (k : ℕ) (a a' : unitInterval) (ha : a ≤ a') (wa : (a' : ℝ) - a ≤ ε * 2 ^ k) :
      (R a s t).trans (C t a a') = (C s a a').trans (R a' s t) := by
    induction k generalizing a a' with
    | zero =>
        rw [pow_zero, mul_one] at wa
        exact strip a a' ha wa n s t hs ws
    | succ k ih =>
        let m := Set.Icc.convexComb a a' halfParameter
        rw [pow_succ, ← mul_assoc] at wa
        obtain ⟨wl, wr⟩ := midpointBounds a a' m rfl _ wa
        have hl := ih a m (Set.Icc.le_convexComb ha _) wl
        have hr := ih m a' (Set.Icc.convexComb_le ha _) wr
        rw [colSplit t a a', colSplit s a a', ← LinearEquiv.trans_assoc, hl,
          LinearEquiv.trans_assoc, hr, ← LinearEquiv.trans_assoc]
  have width : (1 : ℝ) - 0 ≤ ε * 2 ^ n := by
    dsimp only [ε]
    rw [← mul_pow]
    norm_num
  have bound : (0 : unitInterval) ≤ 1 := show (0 : ℝ) ≤ 1 from zero_le_one
  have comparison := whole 0 1 bound width n 0 1 bound width
  have castSquare {v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ : B}
      (r : Path v₀ v₁) (s : Path v₁ v₃) (t : Path v₀ v₂) (u : Path v₂ v₃)
      (h₀ : w₀ = v₀) (h₁ : w₁ = v₁) (h₂ : w₂ = v₂) (h₃ : w₃ = v₃)
      (h : (T.transport r).trans (T.transport s) = (T.transport t).trans (T.transport u)) :
      (T.transport (r.cast h₀ h₁)).trans (T.transport (s.cast h₁ h₃)) =
        (T.transport (t.cast h₀ h₂)).trans (T.transport (u.cast h₂ h₃)) := by
    subst w₀ w₁ w₂ w₃
    exact h
  have h₀ : b = H (0, 0) := (H.source 0).symm
  have h₁ : c = H (0, 1) := (H.target 0).symm
  have h₂ : b = H (1, 0) := (H.source 1).symm
  have h₃ : c = H (1, 1) := (H.target 1).symm
  have boundary := castSquare (squareIntervalPath (row 0) 0 1)
    (squareIntervalPath (col 1) 0 1) (squareIntervalPath (col 0) 0 1)
    (squareIntervalPath (row 1) 0 1) h₀ h₁ h₂ h₃ comparison
  have bottom : (squareIntervalPath (row 0) 0 1).cast h₀ h₁ = p := by
    apply Path.ext
    funext u
    change H (0, Set.Icc.convexComb 0 1 u) = p u
    rw [Set.Icc.convexComb_zero_one]
    exact H.apply_zero u
  have top : (squareIntervalPath (row 1) 0 1).cast h₂ h₃ = q := by
    apply Path.ext
    funext u
    change H (1, Set.Icc.convexComb 0 1 u) = q u
    rw [Set.Icc.convexComb_zero_one]
    exact H.apply_one u
  have left : (squareIntervalPath (col 0) 0 1).cast h₀ h₂ = Path.refl b := by
    apply Path.ext
    funext u
    exact H.source _
  have right : (squareIntervalPath (col 1) 0 1).cast h₁ h₃ = Path.refl c := by
    apply Path.ext
    funext u
    exact H.target _
  rw [bottom, top, left, right, T.refl, T.refl, LinearEquiv.trans_refl,
    LinearEquiv.refl_trans] at boundary
  exact boundary

private theorem chartPathTransport_walk
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (T : ChartPathTransport π) {b c : B} (walk : CompactChartWalk π b c) :
    ∃ p : Path b c, Path.Homotopic.Quotient.mk p = pathClass walk ∧
      T.transport p = walk.chartWalkH1Transport := by
  induction walk with
  | nil b => exact ⟨Path.refl b, rfl, T.refl b⟩
  | step chart segment tail ih =>
      obtain ⟨q, hq, hT⟩ := ih
      let p := segment.map (f := Subtype.val) continuous_subtype_val
      refine ⟨p.trans q, ?_, ?_⟩
      · change (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q) =
          (Path.Homotopic.Quotient.mk p).trans (pathClass tail)
        rw [hq]
      · change T.transport (p.trans q) =
          (chart.geometricH1Transport _ _).trans tail.chartWalkH1Transport
        rw [T.trans, T.chart chart segment, hT]

theorem chartWalk_homotopy_invariant_aux
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (localProducts : HasOpenProducts π) {b c : B}
    (first second : CompactChartWalk π b c) (samePath : pathClass first = pathClass second) :
    b6m_H1Equiv (fibreMove first) = b6m_H1Equiv (fibreMove second) := by
  obtain ⟨T⟩ := openChartPathTransport_exists_aux localProducts
  obtain ⟨p, hp, hTp⟩ := chartPathTransport_walk T first
  obtain ⟨q, hq, hTq⟩ := chartPathTransport_walk T second
  have h := openChartPathTransport_homotopic_aux localProducts T p q
    (hp.trans (samePath.trans hq.symm))
  rw [fibreMove_H1_eq_chartWalkH1Transport, fibreMove_H1_eq_chartWalkH1Transport,
    ← hTp, ← hTq]
  exact h

theorem chartWalk_deck_natural_aux
    {B X G : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b})
    {b c : B} (walk : CompactChartWalk π b c) (compatible : PreservesDeck act walk)
    (g : G) (x : {x : X // π x = b}) :
    fibreMove walk (act b g x) = act c g (fibreMove walk x) := by
  induction walk with
  | nil b => rfl
  | @step U F instF hF chart b c d segment tail ih =>
      obtain ⟨square, tailCompatible⟩ := compatible
      change fibreMove tail ((chart.fibreCoordinate c).symm
        (chart.fibreCoordinate b (act b.val g x))) =
          act d g (fibreMove tail ((chart.fibreCoordinate c).symm (chart.fibreCoordinate b x)))
      rw [square g x]
      exact ih tailCompatible _

end HodgeLean.Foundations.Library.Families.CompactChartContinuation
