module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic21Defs
public import Mathlib.Analysis.Normed.Module.Connected

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic21ProofsPart1
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.AnalyticDivisorAlgebraic21

open Filter Set Topology
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open HodgeLean.Foundations.AnalyticDivisorAlgebraic7
open HodgeLean.Foundations.AnalyticDivisorAlgebraic8
open HodgeLean.Foundations.AnalyticDivisorAlgebraic14
open HodgeLean.Foundations.AnalyticDivisorAlgebraic17

theorem gaga21_carrier_nonempty_contained_aux {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f) (C : gaga21_GlobalComponent V f) :
    (gaga21_componentCarrier C).Nonempty ∧ gaga21_componentCarrier C ⊆ U := by
  constructor
  · exact ⟨(Quotient.out C).point, Quotient.out C, Quotient.out_eq C, rfl⟩
  · rintro q ⟨a, -, rfl⟩
    rw [← hD.2.1]
    exact mem_iUnion_of_mem a.chart a.mem_chart

theorem gaga21_a2_connected_factor {E : Type} [TopologicalSpace E]
    {k : ℕ} (P : Fin k → E → ℂ) {R : Set E} (hR : IsConnected R)
    (hP : ∀ j, ContinuousOn (P j) R)
    (hz : ∀ x ∈ R, ∃ j, P j x = 0)
    (hu : ∀ x ∈ R, ∀ j l, P j x = 0 → P l x = 0 → j = l) :
    ∃ j, ∀ x ∈ R, P j x = 0 := by
  classical
  letI : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  obtain ⟨x, hx⟩ := hR.nonempty
  obtain ⟨j, hj⟩ := hz x hx
  have hc (l : Fin k) : IsClosed {y : R | P l y = 0} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hP l)) continuous_const
  have he : {y : R | P j y = 0}ᶜ = ⋃ l : {l : Fin k // l ≠ j},
      {y : R | P l.val y = 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨l, hl⟩ := hz y y.property
      exact mem_iUnion.mpr ⟨⟨l, fun h ↦ hy (h ▸ hl)⟩, hl⟩
    · intro hy hjy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hy
      exact l.property (hu y y.property l j hl hjy)
  have ho : IsOpen {y : R | P j y = 0} := by
    rw [← isClosed_compl_iff, he]
    exact isClosed_iUnion_of_finite fun l ↦ hc l.val
  have hall := (show IsClopen {y : R | P j y = 0} from ⟨hc j, ho⟩).eq_univ
    ⟨⟨x, hx⟩, hj⟩
  exact ⟨j, fun y hy ↦ Set.eq_univ_iff_forall.mp hall ⟨y, hy⟩⟩

theorem gaga21_a2_nearby_classes {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E}
    {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f) {p : E}
    (hp : p ∈ localDivisorSupport V f) :
    ∀ᶠ y in 𝓝 p, ∀ a : gaga21_LocalFactorOccurrence V f, a.point = y →
      p ∈ gaga21_componentCarrier (Quotient.mk (gaga21_componentSetoid V f) a) := by
  classical
  obtain ⟨i, hpi, hfi⟩ := hp
  obtain ⟨k, u, P, m, hu, hu0, hP, hc, hfac⟩ :=
    gaga21_br_decomposition (hD.2.2.1 i p hpi) hfi (hD.2.2.2.1 i p hpi)
  let b (j : Fin k) : gaga21_LocalFactorOccurrence V f :=
    { chart := i, point := p, mem_chart := hpi, count := k, unit := u,
      factors := P, exponents := m, selected := j, unit_analytic := hu, unit_ne := hu0,
      factor_data := hP, coprime := hc, factorization := hfac,
      selected_zero := (hP j).2.1.1 }
  choose W R hWo hpW hWU hRc hRreg hRW hdense hcap using
    (fun j ↦ gaga21_br_branch_piece hD (b j) isOpen_univ (mem_univ _))
  have hdata : ∀ᶠ y in 𝓝 p, y ∈ V i ∧ (∀ j, y ∈ W j) ∧
      (∀ j, AnalyticAt ℂ (P j) y) ∧ u y ≠ 0 ∧
      f i y = u y * ∏ j, P j y ^ m j ∧
      ∀ j, P j y = 0 → y ∈ gaga21_regularSupport V f →
        ∀ l, l ≠ j → P l y ≠ 0 := by
    filter_upwards [(hD.1 i).mem_nhds hpi,
      eventually_all.mpr (fun j ↦ (hWo j).mem_nhds (hpW j)),
      eventually_all.mpr (fun j ↦ (hP j).1.eventually_analyticAt),
      hu.continuousAt.eventually_ne hu0, hfac,
      eventually_all.mpr (fun j ↦ gaga21_br_regularSupport_clean hD (b j))]
      with y hyV hyW hya hyu hyf hyc
    exact ⟨hyV, hyW, hya, hyu, hyf, hyc⟩
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp hdata
  filter_upwards [hNo.mem_nhds hpN] with y hy a hay
  have haN : a.point ∈ N := hay.symm ▸ hy
  obtain ⟨O, S, hOo, haO, hON, hSc, hSreg, hSO, _, hScap⟩ :=
    gaga21_br_branch_piece hD a hNo haN
  have hSN : S ⊆ N := hSO.trans hON
  have hz : ∀ x ∈ S, ∃ j, P j x = 0 := by
    intro x hx
    have hdx := hN x (hSN hx)
    have hfx := (spec_mem_localDivisorSupport_iff hD i x hdx.1).mp (hSreg hx).1
    rw [hdx.2.2.2.2.1, mul_eq_zero, or_iff_right hdx.2.2.2.1,
      Finset.prod_eq_zero_iff] at hfx
    obtain ⟨j, _, hj⟩ := hfx
    exact ⟨j, (pow_eq_zero_iff (Nat.ne_of_gt (hP j).2.2)).mp hj⟩
  obtain ⟨j, hj⟩ := gaga21_a2_connected_factor P hSc
    (fun j x hx ↦ ((hN x (hSN hx)).2.2.1 j).continuousAt.continuousWithinAt) hz
    (by
      intro x hx j l hj hl
      by_contra hne
      exact (hN x (hSN hx)).2.2.2.2.2 j hj (hSreg hx) l (Ne.symm hne) hl)
  have hcont : gaga21_continuation (b j) a := by
    refine ⟨R j, hRc j, hRreg j, ?_, ?_⟩
    · filter_upwards [(hWo j).mem_nhds (hpW j)] with x hx hx0 hxr
      exact hcap j x hx hx0 hxr
    · filter_upwards [hOo.mem_nhds haO] with x hx hx0 hxr
      have hxS := hScap x hx hx0 hxr
      exact hcap j x ((hN x (hSN hxS)).2.1 j) (hj x hxS) hxr
  exact ⟨b j, Quotient.sound (Relation.EqvGen.rel _ _ hcont), rfl⟩

theorem gaga21_carrier_closed_aux {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f) (C : gaga21_GlobalComponent V f) :
    IsClosed (((↑) : U → E) ⁻¹' gaga21_componentCarrier C) := by
  classical
  have hs : gaga21_componentCarrier C ⊆ localDivisorSupport V f := by
    rintro x ⟨a, _, rfl⟩
    refine ⟨a.chart, a.mem_chart, ?_⟩
    rw [a.factorization.self_of_nhds]
    have hz : ∏ j, a.factors j a.point ^ a.exponents j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a.selected)
        ((pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2)).mpr a.selected_zero)
    exact mul_eq_zero.mpr (Or.inr hz)
  apply isClosed_iff_frequently.mpr
  intro p hp
  have hpS : (p : E) ∈ localDivisorSupport V f :=
    isClosed_iff_frequently.mp (spec_isClosed_localDivisorSupport hD).2 p
      (hp.mono fun y hy ↦ hs hy)
  have hn := (continuous_subtype_val.tendsto p).eventually (gaga21_a2_nearby_classes hD hpS)
  obtain ⟨y, hy, hny⟩ := (hp.and_eventually hn).exists
  obtain ⟨a, ha, hay⟩ := hy
  have hm := hny a hay
  rwa [ha] at hm

section RegularCarrier
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}

theorem gaga21_b2_factor_support (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ localDivisorSupport V f := by
  filter_upwards [(hD.1 a.chart).mem_nhds a.mem_chart, a.factorization] with y hy he hz
  apply (spec_mem_localDivisorSupport_iff hD a.chart y hy).mpr
  have hprod : ∏ j, a.factors j y ^ a.exponents j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a.selected)
      (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2) |>.mpr hz)
  rw [he, hprod, mul_zero]

theorem gaga21_b2_carrier_support (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) :
    gaga21_componentCarrier C ⊆ localDivisorSupport V f := by
  rintro p ⟨a, _, rfl⟩
  exact (gaga21_b2_factor_support hD a).self_of_nhds a.selected_zero

theorem gaga21_b2_occurrence (hD : IsLocalDivisorData U V f)
    {p : E} (hp : p ∈ localDivisorSupport V f) :
    ∃ a : gaga21_LocalFactorOccurrence V f, a.point = p := by
  obtain ⟨i, hi, hz⟩ := hp
  obtain ⟨k, u, P, m, hu, hu0, hP, hcop, hfac⟩ :=
    gaga21_br_decomposition (hD.2.2.1 i p hi) hz (hD.2.2.2.1 i p hi)
  have hp : ∏ j, P j p ^ m j = 0 :=
    (mul_eq_zero.mp (hfac.self_of_nhds.symm.trans hz)).resolve_left hu0
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨⟨i, p, hi, k, u, P, m, j, hu, hu0, hP, hcop, hfac,
    eq_zero_of_pow_eq_zero hj⟩, rfl⟩

theorem gaga21_b2_regular_equation (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) (hp : a.point ∈ gaga21_regularSupport V f) :
    ∀ᶠ y in 𝓝 a.point, y ∈ localDivisorSupport V f ↔ a.factor y = 0 := by
  exact ((gaga21_br_regularSupport_of_clean hD a).self_of_nhds a.selected_zero
    ((gaga21_br_regular_of_regularSupport hD a).self_of_nhds a.selected_zero hp).2
    ((gaga21_br_regularSupport_clean hD a).self_of_nhds a.selected_zero hp)).2

theorem gaga21_b2_regular_nearby_class (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) (hp : a.point ∈ gaga21_regularSupport V f) :
    ∀ᶠ y in 𝓝 a.point, ∀ b : gaga21_LocalFactorOccurrence V f, b.point = y →
      Quotient.mk (gaga21_componentSetoid V f) b = Quotient.mk (gaga21_componentSetoid V f) a := by
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.mp (gaga21_b2_regular_equation hD a hp)
  obtain ⟨W, R, hWo, hpW, hWO, hc, hRS, hRW, hd, hcap⟩ :=
    gaga21_br_branch_piece hD a hOo hpO
  filter_upwards [hWo.mem_nhds hpW] with y hy b hb
  apply Quotient.sound
  apply Relation.EqvGen.symm
  apply Relation.EqvGen.rel
  refine ⟨R, hc, hRS, ?_, ?_⟩
  · exact Filter.Eventually.mono (hWo.mem_nhds hpW) fun z hz hza hzs ↦ hcap z hz hza hzs
  · have hbW : b.point ∈ W := hb ▸ hy
    filter_upwards [hWo.mem_nhds hbW, gaga21_b2_factor_support hD b] with z hz hzb hzero hzs
    exact hcap z hz ((hO z (hWO hz)).mp (hzb hzero)) hzs

theorem gaga21_b2_branch_piece {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) {O : Set E} (hOo : IsOpen O) (hpO : a.point ∈ O) :
    ∃ W R : Set E, IsOpen W ∧ a.point ∈ W ∧ W ⊆ O ∧ IsConnected R ∧
      R ⊆ gaga21_regularSupport V f ∧ R ⊆ W ∧ (∀ x ∈ R, a.factor x = 0) ∧
      {x ∈ W | a.factor x = 0} ⊆ closure R ∧
      ∀ y ∈ W, a.factor y = 0 → y ∈ gaga21_regularSupport V f → y ∈ R := by
  classical
  have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
    eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
  have hdata : ∀ᶠ y in 𝓝 a.point, y ∈ O ∧ (∀ j, AnalyticAt ℂ (a.factors j) y) ∧
      (a.factor y = 0 → fderiv ℂ a.factor y ≠ 0 →
        (∀ j, j ≠ a.selected → a.factors j y ≠ 0) → y ∈ gaga21_regularSupport V f) ∧
      (a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor) ∧
      (a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        ∀ j, j ≠ a.selected → a.factors j y ≠ 0) := by
    filter_upwards [hOo.mem_nhds hpO, han, gaga21_br_regularSupport_of_clean hD a,
      gaga21_br_regular_of_regularSupport hD a, gaga21_br_regularSupport_clean hD a]
      with y hyO hya hyf hyr hyc
    exact ⟨hyO, hya, fun hz hd ho ↦ (hyf hz hd ho).1, hyr, hyc⟩
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp hdata
  obtain ⟨W, hWo, hpW, hWN, hc, hd⟩ := gaga21_br_regular_locus_within a.point a.factor
    (a.factor_data a.selected).1 (a.factor_data a.selected).2.1 hNo hpN
  let Q (j : Fin a.count) (x : E) : ℂ := if j = a.selected then 1 else a.factors j x
  have hQa : ∀ j, AnalyticOnNhd ℂ (Q j) W := by
    intro j x hx
    by_cases hj : j = a.selected
    · simpa only [Q, if_pos hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : E ↦ (1 : ℂ)) x)
    · simpa only [Q, if_neg hj] using (hN x (hWN hx)).2.1 j
  have hne (j : Fin a.count) :
      {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W | Q j x ≠ 0}.Nonempty := by
    by_cases hj : j = a.selected
    · obtain ⟨x, hx⟩ := hc.1
      exact ⟨x, hx, by simp only [Q, if_pos hj, ne_eq, one_ne_zero, not_false_eq_true]⟩
    · by_contra hn
      have hzero : ∀ x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W,
          a.factors j x = 0 := by
        intro x hx
        by_contra hz
        exact hn ⟨x, hx, by simpa only [Q, if_neg hj] using hz⟩
      have he : ∀ᶠ x in 𝓝 a.point, a.factor x = 0 → a.factors j x = 0 := by
        filter_upwards [hWo.mem_nhds hpW] with x hx hxa
        exact tendsto_nhds_unique_of_frequently_eq ((hN x (hWN hx)).2.1 j).continuousAt
          tendsto_const_nhds ((mem_closure_iff_frequently.mp (hd ⟨hx, hxa⟩)).mono
            fun y hy ↦ hzero y hy)
      obtain ⟨c, hca, hdiv⟩ := gaga21_br_nullstellensatz a.point a.factor (a.factors j)
        (a.factor_data a.selected).1 (a.factor_data j).1
        (a.factor_data a.selected).2.1 he
      exact a.coprime (Ne.symm hj) ⟨a.factor, (fun _ ↦ 1), c,
        (a.factor_data a.selected).1, analyticAt_const, hca, a.selected_zero,
        Eventually.of_forall (fun x ↦ (mul_one (a.factor x)).symm), hdiv⟩
  obtain ⟨hcR, hdR⟩ := gaga21_br_regular_complement_finite Q hWo
    (fun x hx ↦ (hN x (hWN hx)).2.1 a.selected) hQa hc hne
  let R := {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W | ∀ j, Q j x ≠ 0}
  refine ⟨W, R, hWo, hpW, fun x hx ↦ (hN x (hWN hx)).1, hcR, ?_,
    (fun x hx ↦ hx.1.2), (fun x hx ↦ hx.1.1.1), hd.trans (closure_minimal hdR isClosed_closure), ?_⟩
  · intro x hx
    apply (hN x (hWN hx.1.2)).2.2.1 hx.1.1.1 hx.1.1.2
    intro j hj
    simpa only [Q, if_neg hj] using hx.2 j
  · intro y hy hy0 hyR
    have hdy := hN y (hWN hy)
    refine ⟨⟨hdy.2.2.2.1 hy0 hyR, hy⟩, ?_⟩
    intro j
    by_cases hj : j = a.selected
    · simp only [Q, if_pos hj, ne_eq, one_ne_zero, not_false_eq_true]
    · simpa only [Q, if_neg hj] using hdy.2.2.2.2 hy0 hyR j hj

theorem gaga21_b2_regular_carrier_local (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) {p : E} (hp : p ∈ gaga21_regularSupport V f) :
    ∀ᶠ y in 𝓝 p, y ∈ gaga21_regularSupport V f →
      (y ∈ gaga21_componentCarrier C ↔ p ∈ gaga21_componentCarrier C) := by
  obtain ⟨a, rfl⟩ := gaga21_b2_occurrence hD hp.1
  have hn := gaga21_b2_regular_nearby_class hD a hp
  filter_upwards [hn] with y hy hys
  constructor
  · rintro ⟨b, hb, hby⟩
    exact ⟨a, (hy b hby).symm.trans hb, rfl⟩
  · rintro ⟨b, hb, hbp⟩
    obtain ⟨c, hc⟩ := gaga21_b2_occurrence hD hys.1
    exact ⟨c, (hy c hc).trans ((hn.self_of_nhds b hbp).symm.trans hb), hc⟩

theorem gaga21_b2_regular_carrier_clopen (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) :
    IsClopen (((↑) : gaga21_regularSupport V f → E) ⁻¹' gaga21_componentCarrier C) := by
  constructor
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (gaga21_b2_regular_carrier_local hD C p.property)] with y hy
    exact fun hm ↦ hp ((hy y.property).mp hm)
  · rw [isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (gaga21_b2_regular_carrier_local hD C p.property)] with y hy
    exact (hy y.property).mpr hp

theorem gaga21_b2_connected_carrier (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) {R : Set E} (hc : IsPreconnected R)
    (hRS : R ⊆ gaga21_regularSupport V f)
    (hm : (R ∩ gaga21_componentCarrier C).Nonempty) : R ⊆ gaga21_componentCarrier C := by
  have hc' : IsPreconnected (((↑) : gaga21_regularSupport V f → E) ⁻¹' R) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hRS]
  obtain ⟨p, hpR, hpC⟩ := hm
  have hh := hc'.subset_isClopen (gaga21_b2_regular_carrier_clopen hD C)
    ⟨⟨p, hRS hpR⟩, hpR, hpC⟩
  exact fun y hy ↦ hh (show (⟨y, hRS hy⟩ : gaga21_regularSupport V f) ∈
    ((↑) : gaga21_regularSupport V f → E) ⁻¹' R from hy)

theorem gaga21_b2_frequent_regular (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∃ᶠ y in 𝓝 a.point, a.factor y = 0 ∧ y ∈ gaga21_regularSupport V f := by
  obtain ⟨W, R, _, hpW, _, _, hRS, _, hRzero, hd, _⟩ :=
    gaga21_b2_branch_piece hD a isOpen_univ (mem_univ _)
  exact (mem_closure_iff_frequently.mp (hd ⟨hpW, a.selected_zero⟩)).mono
    fun y hy ↦ ⟨hRzero y hy, hRS hy⟩

theorem gaga21_b2_edge_component (hD : IsLocalDivisorData U V f)
    {a b : gaga21_LocalFactorOccurrence V f} (hab : gaga21_continuation a b) (x : E)
    (ha : ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
      y ∈ connectedComponentIn (gaga21_regularSupport V f) x) :
    ∀ᶠ y in 𝓝 b.point, b.factor y = 0 → y ∈ gaga21_regularSupport V f →
      y ∈ connectedComponentIn (gaga21_regularSupport V f) x := by
  obtain ⟨R, hc, hRS, hRa, hRb⟩ := hab
  obtain ⟨y, hy, hya, hyr⟩ :=
    ((gaga21_b2_frequent_regular hD a).and_eventually (ha.and hRa)).exists
  have hyK := hya hy.1 hy.2
  have hyR := hyr hy.1 hy.2
  have hRK : R ⊆ connectedComponentIn (gaga21_regularSupport V f) x := by
    rw [connectedComponentIn_eq hyK]
    exact hc.2.subset_connectedComponentIn hyR hRS
  exact hRb.mono fun z hz hz0 hzS ↦ hRK (hz hz0 hzS)

theorem gaga21_b2_equiv_component (hD : IsLocalDivisorData U V f)
    {a b : gaga21_LocalFactorOccurrence V f}
    (hab : Relation.EqvGen gaga21_continuation a b) (x : E) :
    (∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
      y ∈ connectedComponentIn (gaga21_regularSupport V f) x) ↔
    (∀ᶠ y in 𝓝 b.point, b.factor y = 0 → y ∈ gaga21_regularSupport V f →
      y ∈ connectedComponentIn (gaga21_regularSupport V f) x) := by
  induction hab with
  | rel a b hab =>
    refine ⟨gaga21_b2_edge_component hD hab x, ?_⟩
    obtain ⟨R, hc, hRS, ha, hb⟩ := hab
    exact gaga21_b2_edge_component hD ⟨R, hc, hRS, hb, ha⟩ x
  | refl a => exact Iff.rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ihab ihbc => exact ihab.trans ihbc

theorem gaga21_b2_regular_connected (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) :
    IsConnected (gaga21_regularSupport V f ∩ gaga21_componentCarrier C) := by
  let a := Quotient.out C
  have haC : Quotient.mk (gaga21_componentSetoid V f) a = C := Quotient.out_eq C
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.mp (gaga21_br_germ_in_carrier hD a)
  obtain ⟨W, R, hWo, hpW, hWO, hc, hRS, hRW, hz, hd, hcap⟩ :=
    gaga21_b2_branch_piece hD a hOo hpO
  obtain ⟨x, hx⟩ := hc.1
  have hxC : x ∈ gaga21_componentCarrier C := by
    rw [← haC]
    exact hO x (hWO (hRW hx)) (hz x hx)
  have hRK := hc.2.subset_connectedComponentIn hx hRS
  have hKC := gaga21_b2_connected_carrier hD C isPreconnected_connectedComponentIn
    (connectedComponentIn_subset (gaga21_regularSupport V f) x)
    ⟨x, mem_connectedComponentIn (hRS hx), hxC⟩
  have haK : ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
      y ∈ connectedComponentIn (gaga21_regularSupport V f) x := by
    filter_upwards [hWo.mem_nhds hpW] with y hy hy0 hyS
    exact hRK (hcap y hy hy0 hyS)
  have he : gaga21_regularSupport V f ∩ gaga21_componentCarrier C =
      connectedComponentIn (gaga21_regularSupport V f) x := by
    apply Subset.antisymm
    · rintro p ⟨hpS, b, hbC, rfl⟩
      have hab : Relation.EqvGen gaga21_continuation a b :=
        Quotient.exact (haC.trans hbC.symm)
      exact ((gaga21_b2_equiv_component hD hab x).mp haK).self_of_nhds b.selected_zero hpS
    · exact fun p hp ↦ ⟨connectedComponentIn_subset _ _ hp, hKC hp⟩
  rw [he]
  exact isConnected_connectedComponentIn_iff.mpr (hRS hx)

theorem gaga21_b2_carrier_approximation (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) :
    gaga21_componentCarrier C ⊆ closure (gaga21_regularSupport V f ∩ gaga21_componentCarrier C) := by
  rintro p ⟨a, haC, rfl⟩
  apply mem_closure_iff_frequently.mpr
  apply ((gaga21_b2_frequent_regular hD a).and_eventually
    (gaga21_br_germ_in_carrier hD a)).mono
  intro y hy
  exact ⟨hy.1.2, haC ▸ hy.2 hy.1.1⟩

end RegularCarrier

theorem gaga21_carrier_regular_connected_aux {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f) (C : gaga21_GlobalComponent V f) :
    IsConnected (gaga21_regularSupport V f ∩ gaga21_componentCarrier C) ∧
    IsConnected {p | p ∈ gaga21_componentCarrier C ∧ ∃ h : E → ℂ,
      AnalyticAt ℂ h p ∧ h p = 0 ∧ fderiv ℂ h p ≠ 0 ∧
      ∀ᶠ y in 𝓝 p, y ∈ gaga21_componentCarrier C ↔ h y = 0} := by
  have hc := gaga21_b2_regular_connected hD C
  refine ⟨hc, hc.subset_closure ?_ ?_⟩
  · rintro p ⟨hpS, a, haC, hpa⟩
    obtain ⟨hsupport, h, hh, hh0, hhd, hheq⟩ := hpS
    refine ⟨⟨a, haC, hpa⟩, h, hh, hh0, hhd, ?_⟩
    have hpS : a.point ∈ gaga21_regularSupport V f :=
      by
        rw [hpa]
        exact ⟨hsupport, h, hh, hh0, hhd, hheq⟩
    have he := gaga21_b2_regular_equation hD a hpS
    have hg := gaga21_br_germ_in_carrier hD a
    rw [hpa] at he hg
    filter_upwards [hheq, he, hg] with y hyh hye hyg
    constructor
    · intro hyC
      exact hyh.mp (gaga21_b2_carrier_support hD C hyC)
    · intro hy0
      exact haC ▸ hyg (hye.mp (hyh.mpr hy0))
  · intro p hp
    exact gaga21_b2_carrier_approximation hD C hp.1

theorem gaga21_carrier_density_aux {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f) (C : gaga21_GlobalComponent V f) :
    closure (gaga21_regularSupport V f ∩ gaga21_componentCarrier C) ∩ U =
      gaga21_componentCarrier C := by
  classical
  have hCU := (gaga21_carrier_nonempty_contained_aux hD C).2
  apply Subset.antisymm
  · obtain ⟨F, hF, he⟩ := isClosed_induced_iff.mp (gaga21_carrier_closed_aux hD C)
    have hCF : gaga21_componentCarrier C ⊆ F := by
      intro x hx
      have hx' : (⟨x, hCU hx⟩ : U) ∈ ((↑) : U → E) ⁻¹' gaga21_componentCarrier C := hx
      rw [← he] at hx'
      exact hx'
    rintro x ⟨hx, hxU⟩
    have hxF := closure_minimal (inter_subset_right.trans hCF) hF hx
    have hx' : (⟨x, hxU⟩ : U) ∈ ((↑) : U → E) ⁻¹' F := hxF
    rw [he] at hx'
    exact hx'
  · intro q hq
    refine ⟨?_, hCU hq⟩
    obtain ⟨a, haC, rfl⟩ := hq
    have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
      eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
    obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp
      (han.and ((gaga21_br_regularSupport_of_clean hD a).and
        (gaga21_br_germ_in_carrier hD a)))
    obtain ⟨W, hWo, hpW, hWN, hc, hd⟩ := gaga21_br_regular_locus_within a.point a.factor
      (a.factor_data a.selected).1 (a.factor_data a.selected).2.1 hNo hpN
    let Q (j : Fin a.count) (x : E) : ℂ := if j = a.selected then 1 else a.factors j x
    have hQa : ∀ j, AnalyticOnNhd ℂ (Q j) W := by
      intro j x hx
      by_cases hj : j = a.selected
      · simpa only [Q, if_pos hj] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : E ↦ (1 : ℂ)) x)
      · simpa only [Q, if_neg hj] using (hN x (hWN hx)).1 j
    have hne (j : Fin a.count) :
        {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W | Q j x ≠ 0}.Nonempty := by
      by_cases hj : j = a.selected
      · obtain ⟨x, hx⟩ := hc.1
        exact ⟨x, hx, by simp only [Q, if_pos hj, ne_eq, one_ne_zero, not_false_eq_true]⟩
      · by_contra hn
        have hzero : ∀ x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W,
            a.factors j x = 0 := by
          intro x hx
          by_contra hz
          exact hn ⟨x, hx, by simpa only [Q, if_neg hj] using hz⟩
        have he : ∀ᶠ x in 𝓝 a.point, a.factor x = 0 → a.factors j x = 0 := by
          filter_upwards [hWo.mem_nhds hpW] with x hx hxa
          exact tendsto_nhds_unique_of_frequently_eq ((hN x (hWN hx)).1 j).continuousAt
            tendsto_const_nhds ((mem_closure_iff_frequently.mp (hd ⟨hx, hxa⟩)).mono
              fun y hy ↦ hzero y hy)
        obtain ⟨c, hca, hdiv⟩ := gaga21_br_nullstellensatz a.point a.factor (a.factors j)
          (a.factor_data a.selected).1 (a.factor_data j).1
          (a.factor_data a.selected).2.1 he
        exact a.coprime (Ne.symm hj) ⟨a.factor, (fun _ ↦ 1), c,
          (a.factor_data a.selected).1, analyticAt_const, hca, a.selected_zero,
          Eventually.of_forall (fun x ↦ (mul_one (a.factor x)).symm), hdiv⟩
    have hdR := (gaga21_br_regular_complement_finite Q hWo
      (fun x hx ↦ (hN x (hWN hx)).1 a.selected) hQa hc hne).2
    apply closure_mono (s := {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W |
      ∀ j, Q j x ≠ 0}) ?_ ((hd.trans (closure_minimal hdR isClosed_closure))
        ⟨hpW, a.selected_zero⟩)
    intro x hx
    have hxN := hN x (hWN hx.1.2)
    refine ⟨(hxN.2.1 hx.1.1.1 hx.1.1.2 ?_).1, ?_⟩
    · intro j hj
      simpa only [Q, if_neg hj] using hx.2 j
    · rw [← haC]
      exact hxN.2.2 hx.1.1.1

section FiniteBranches

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}

theorem gaga21_d2_prime_factor {t : ℕ} {F A w s : E → ℂ} {q : E}
    {P : Fin t → E → ℂ} {m : Fin t → ℕ}
    (hA : AnalyticAt ℂ A q) (hiA : IsIrreducibleAt A q)
    (hs : AnalyticAt ℂ s q) (hdiv : F =ᶠ[𝓝 q] fun y ↦ A y * s y)
    (hw : AnalyticAt ℂ w q) (hw0 : w q ≠ 0)
    (hP : ∀ j, AnalyticAt ℂ (P j) q)
    (hfac : F =ᶠ[𝓝 q] fun y ↦ w y * ∏ j, P j y ^ m j) :
    ∃ j, ∃ c : E → ℂ, AnalyticAt ℂ c q ∧
      P j =ᶠ[𝓝 q] fun y ↦ A y * c y := by
  have hdim : Module.finrank ℂ E ≠ 0 := by
    intro hz
    let e := gaga21_br_coord_fin (E := E) hz
    exact AnalyticDivisorAlgebraic18.gaga18_no_irreducible_zero (e q)
      (fun y ↦ A (e.symm y))
      ((gaga21_br_irreducible e.symm A (e q)).2 (by simpa using hiA))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim
  let e := gaga21_br_coord (E := E) hn
  have ht : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
    simpa using e.symm.continuous.tendsto (e q)
  have an (g : E → ℂ) (hg : AnalyticAt ℂ g q) :
      AnalyticAt ℂ (fun z ↦ g (e.symm z)) (e q) :=
    hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply q)
  obtain ⟨j, c, hc, he⟩ := gaga17_prime_divides_factor (an A hA)
    ((gaga21_br_irreducible e.symm A (e q)).2 (by simpa using hiA))
    (an s hs) (ht.eventually hdiv) (an w hw) (by simpa using hw0)
    (fun j ↦ an (P j) (hP j)) (ht.eventually hfac)
  refine ⟨j, fun z ↦ c (e z), (gaga21_br_analyticAt e c q).2 hc, ?_⟩
  simpa only [Filter.EventuallyEq, ContinuousLinearEquiv.symm_apply_apply] using
    (e.continuous.tendsto q).eventually he

theorem gaga21_d2_class_of_containment (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, ∀ b : gaga21_LocalFactorOccurrence V f, b.point = y →
      (∀ᶠ z in 𝓝 y, b.factor z = 0 → a.factor z = 0) →
      Quotient.mk (gaga21_componentSetoid V f) b = Quotient.mk (gaga21_componentSetoid V f) a := by
  obtain ⟨W, R, hWo, hpW, _, hc, hreg, _, _, hcap⟩ :=
    gaga21_br_branch_piece hD a isOpen_univ (mem_univ _)
  filter_upwards [hWo.mem_nhds hpW] with y hy b hb hba
  apply Eq.symm
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨R, hc, hreg, ?_, ?_⟩
  · filter_upwards [hWo.mem_nhds hpW] with z hz hza hzr
    exact hcap z hz hza hzr
  · rw [hb]
    filter_upwards [hWo.mem_nhds hy, hba] with z hz hza hzb hzr
    exact hcap z hz (hza hzb) hzr

theorem gaga21_d2_factor_zero_chart (hD : IsLocalDivisorData U V f)
    (b : gaga21_LocalFactorOccurrence V f) (i : ι) (hi : b.point ∈ V i) :
    ∀ᶠ z in 𝓝 b.point, b.factor z = 0 → f i z = 0 := by
  obtain ⟨u, _, _, he⟩ := hD.2.2.2.2 i b.chart b.point ⟨hi, b.mem_chart⟩
  filter_upwards [he, b.factorization] with z hz hfac hzero
  have hp : ∏ j, b.factors j z ^ b.exponents j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ b.selected)
      (pow_eq_zero_iff (Nat.ne_of_gt (b.factor_data b.selected).2.2) |>.mpr hzero)
  rw [hz, hfac, hp, mul_zero, mul_zero]

theorem gaga21_d2_local_classification (hD : IsLocalDivisorData U V f)
    (q : E) (i : ι) (hqi : q ∈ V i) (hfq : f i q = 0) :
    ∃ k : ℕ, ∃ a : Fin k → gaga21_LocalFactorOccurrence V f,
      (∀ j, (a j).point = q ∧ (a j).chart = i) ∧
      ∀ᶠ y in 𝓝 q, ∀ b : gaga21_LocalFactorOccurrence V f, b.point = y →
        ∃ j, Quotient.mk (gaga21_componentSetoid V f) b =
            Quotient.mk (gaga21_componentSetoid V f) (a j) ∧
          ∃ c : E → ℂ, AnalyticAt ℂ c y ∧
            (a j).factor =ᶠ[𝓝 y] fun z ↦ b.factor z * c z := by
  obtain ⟨k, u, P, m, hu, hu0, hP, hc, hfac⟩ :=
    gaga21_br_decomposition (hD.2.2.1 i q hqi) hfq (hD.2.2.2.1 i q hqi)
  let a (j : Fin k) : gaga21_LocalFactorOccurrence V f :=
    { chart := i, point := q, mem_chart := hqi, count := k, unit := u,
      factors := P, exponents := m, selected := j, unit_analytic := hu, unit_ne := hu0,
      factor_data := hP, coprime := hc, factorization := hfac, selected_zero := (hP j).2.1.1 }
  refine ⟨k, a, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  have hclasses : ∀ᶠ y in 𝓝 q, ∀ j, ∀ b : gaga21_LocalFactorOccurrence V f,
      b.point = y → (∀ᶠ z in 𝓝 y, b.factor z = 0 → (a j).factor z = 0) →
      Quotient.mk (gaga21_componentSetoid V f) b =
        Quotient.mk (gaga21_componentSetoid V f) (a j) :=
    eventually_all.mpr fun j ↦ gaga21_d2_class_of_containment hD (a j)
  have hans : ∀ᶠ y in 𝓝 q, ∀ j, AnalyticAt ℂ (P j) y :=
    eventually_all.mpr fun j ↦ (hP j).1.eventually_analyticAt
  filter_upwards [(hD.1 i).mem_nhds hqi, hu.eventually_analyticAt,
    hu.continuousAt.eventually_ne hu0, hans, hfac.eventually_nhds, hclasses]
    with y hyi huy huy0 hPy hfacy hclass b hb
  have hba : AnalyticAt ℂ b.factor y := hb ▸ (b.factor_data b.selected).1
  have hbi : IsIrreducibleAt b.factor y := hb ▸ (b.factor_data b.selected).2.1
  have hbz : ∀ᶠ z in 𝓝 y, b.factor z = 0 → f i z = 0 := by
    simpa only [hb] using gaga21_d2_factor_zero_chart hD b i (hb ▸ hyi)
  obtain ⟨s, hs, hdiv⟩ := gaga21_br_nullstellensatz y b.factor (f i) hba
    (hD.2.2.1 i y hyi) hbi hbz
  obtain ⟨j, c, hca, he⟩ := gaga21_d2_prime_factor hba hbi hs hdiv huy huy0 hPy hfacy
  refine ⟨j, hclass j b hb ?_, c, hca, he⟩
  filter_upwards [he] with z hz hzb
  change P j z = 0
  rw [hz, hzb, zero_mul]

theorem gaga21_d2_associated_of_divides {A B c : E → ℂ} {q : E}
    (hA : AnalyticAt ℂ A q) (hiA : IsIrreducibleAt A q)
    (hiB : IsIrreducibleAt B q) (hc : AnalyticAt ℂ c q)
    (hdiv : B =ᶠ[𝓝 q] fun z ↦ A z * c z) : AreAssociatedAt A B q := by
  have hc0 : c q ≠ 0 := (hiB.2 A c hA hc hdiv).resolve_left (not_not.mpr hiA.1)
  apply gaga21_br_associated_symm
  refine ⟨c, hc, hc0, ?_⟩
  filter_upwards [hdiv] with z hz
  exact hz.trans (mul_comm _ _)

theorem gaga21_d2_selected_branches (hD : IsLocalDivisorData U V f)
    (C : gaga21_GlobalComponent V f) (q : E) (hq : q ∈ gaga21_componentCarrier C)
    (i : ι) (hqi : q ∈ V i) :
    ∃ k : ℕ, ∃ a : Fin k → gaga21_LocalFactorOccurrence V f,
      0 < k ∧ (∀ j, (a j).point = q ∧ (a j).chart = i ∧
        Quotient.mk (gaga21_componentSetoid V f) (a j) = C) ∧
      (∀ᶠ y in 𝓝 q, y ∈ gaga21_componentCarrier C ↔ ∃ j, (a j).factor y = 0) ∧
      (∀ b : gaga21_LocalFactorOccurrence V f, b.point = q → b.chart = i →
        (Quotient.mk (gaga21_componentSetoid V f) b = C ↔
          ∃ j, AreAssociatedAt b.factor (a j).factor q)) := by
  classical
  obtain ⟨b₀, hb₀C, hb₀q⟩ := hq
  have hfq : f i q = 0 := by
    have hz := (gaga21_d2_factor_zero_chart hD b₀ i (hb₀q ▸ hqi)).self_of_nhds
      b₀.selected_zero
    simpa only [hb₀q] using hz
  obtain ⟨r, A, hA, hmatch⟩ := gaga21_d2_local_classification hD q i hqi hfq
  let J := {j : Fin r // Quotient.mk (gaga21_componentSetoid V f) (A j) = C}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let a (j : Fin (Fintype.card J)) := A (e j).val
  have hnon : Nonempty J := by
    obtain ⟨j, hj, _⟩ := hmatch.self_of_nhds b₀ hb₀q
    exact ⟨⟨j, hj.symm.trans hb₀C⟩⟩
  have ha (j : Fin (Fintype.card J)) : (a j).point = q ∧ (a j).chart = i ∧
      Quotient.mk (gaga21_componentSetoid V f) (a j) = C :=
    ⟨(hA _).1, (hA _).2, (e j).property⟩
  refine ⟨Fintype.card J, a, Fintype.card_pos_iff.mpr hnon, ha, ?_, ?_⟩
  · have hz : ∀ᶠ y in 𝓝 q, ∀ j, (a j).factor y = 0 →
        y ∈ gaga21_componentCarrier C := by
      apply eventually_all.mpr
      intro j
      simpa only [(ha j).1, (ha j).2.2] using gaga21_br_germ_in_carrier hD (a j)
    filter_upwards [hmatch, hz] with y hym hyz
    constructor
    · rintro ⟨b, hbC, hby⟩
      obtain ⟨j, hj, c, _, he⟩ := hym b hby
      let jC : J := ⟨j, hj.symm.trans hbC⟩
      refine ⟨e.symm jC, ?_⟩
      have hab : a (e.symm jC) = A j := by simp only [a, Equiv.apply_symm_apply, jC]
      rw [hab, he.self_of_nhds]
      have hbz : b.factor y = 0 := hby ▸ b.selected_zero
      exact mul_eq_zero_of_left hbz _
    · rintro ⟨j, hj⟩
      exact hyz j hj
  · intro b hbq _
    constructor
    · intro hbC
      obtain ⟨j, hj, c, hc, he⟩ := hmatch.self_of_nhds b hbq
      let jC : J := ⟨j, hj.symm.trans hbC⟩
      refine ⟨e.symm jC, ?_⟩
      have hab : a (e.symm jC) = A j := by simp only [a, Equiv.apply_symm_apply, jC]
      rw [hab]
      exact gaga21_d2_associated_of_divides
        (hbq ▸ (b.factor_data b.selected).1)
        (hbq ▸ (b.factor_data b.selected).2.1)
        ((hA j).1 ▸ ((A j).factor_data (A j).selected).2.1) hc he
    · rintro ⟨j, hj⟩
      have hcontain : ∀ᶠ z in 𝓝 q, b.factor z = 0 → (a j).factor z = 0 := by
        obtain ⟨u, hu, hu0, he⟩ := hj
        filter_upwards [he, hu.continuousAt.eventually_ne hu0] with z hz hzu hzb
        exact (mul_eq_zero.mp (hz.symm.trans hzb)).resolve_left hzu
      have hclass := (gaga21_d2_class_of_containment hD (a j)).self_of_nhds b
        (hbq.trans (ha j).1.symm) (by simpa only [(ha j).1] using hcontain)
      exact hclass.trans (ha j).2.2

end FiniteBranches

theorem gaga21_carrier_finite_local_branches_aux {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f) (C : gaga21_GlobalComponent V f) :
    gaga21_FiniteLocalBranches V f (gaga21_componentCarrier C) ∧
    ∀ q ∈ gaga21_componentCarrier C, ∀ i, q ∈ V i →
      ∃ k : ℕ, ∃ a : Fin k → gaga21_LocalFactorOccurrence V f,
        0 < k ∧ (∀ j, (a j).point = q ∧ (a j).chart = i ∧
          Quotient.mk (gaga21_componentSetoid V f) (a j) = C) ∧
        (∀ᶠ y in 𝓝 q, y ∈ gaga21_componentCarrier C ↔ ∃ j, (a j).factor y = 0) ∧
        (∀ b : gaga21_LocalFactorOccurrence V f, b.point = q → b.chart = i →
          (Quotient.mk (gaga21_componentSetoid V f) b = C ↔
            ∃ j, AreAssociatedAt b.factor (a j).factor q)) := by
  have h := gaga21_d2_selected_branches hD C
  refine ⟨?_, h⟩
  intro q hq i hi
  obtain ⟨k, a, hk, ha, hz, _⟩ := h q hq i hi
  exact ⟨k, a, hk, fun j ↦ ⟨(ha j).1, (ha j).2.1⟩, hz⟩

section MultiplicityComparison
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}

theorem gaga21_e2_order_associated {g h : E → ℂ} {p : E}
    (hh : AnalyticAt ℂ h p) (has : AreAssociatedAt g h p) (v : E) :
    analyticOrderAt (fun t : ℂ ↦ g (p + t • v)) 0 =
      analyticOrderAt (fun t : ℂ ↦ h (p + t • v)) 0 := by
  obtain ⟨u, hu, hu0, he⟩ := has
  have hL : AnalyticAt ℂ (fun t : ℂ ↦ p + t • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hL0 : p + (0 : ℂ) • v = p := by simp
  have ht : Tendsto (fun t : ℂ ↦ p + t • v) (𝓝 0) (𝓝 p) :=
    by simpa only [ContinuousAt, zero_smul, add_zero] using hL.continuousAt
  have hs : (fun t : ℂ ↦ g (p + t • v)) =ᶠ[𝓝 0]
      (fun t : ℂ ↦ u (p + t • v) * h (p + t • v)) := ht.eventually he
  rw [analyticOrderAt_congr hs]
  change analyticOrderAt ((fun t : ℂ ↦ u (p + t • v)) *
    (fun t : ℂ ↦ h (p + t • v))) 0 = _
  have hua : AnalyticAt ℂ (fun t : ℂ ↦ u (p + t • v)) 0 := hu.comp_of_eq hL hL0
  have hha : AnalyticAt ℂ (fun t : ℂ ↦ h (p + t • v)) 0 := hh.comp_of_eq hL hL0
  rw [analyticOrderAt_mul hua hha,
    analyticOrderAt_eq_zero.mpr (Or.inr (by simpa using hu0)), zero_add]

theorem gaga21_e2_transverse_associated {g h : E → ℂ} {p v : E}
    (hh : AnalyticAt ℂ h p) (hh0 : h p = 0)
    (has : AreAssociatedAt g h p) (hv : fderiv ℂ h p v ≠ 0) :
    fderiv ℂ g p v ≠ 0 := by
  obtain ⟨u, hu, hu0, he⟩ := has
  rw [he.fderiv_eq (𝕜 := ℂ)]
  change fderiv ℂ (u * h) p v ≠ 0
  rw [fderiv_mul hu.differentiableAt hh.differentiableAt, hh0,
    zero_smul, add_zero]
  exact mul_ne_zero hu0 hv

theorem gaga21_e2_order_near (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, y ∈ V a.chart ∧
      (a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        ∀ h : E → ℂ, AnalyticAt ℂ h y → h y = 0 → fderiv ℂ h y ≠ 0 →
        (∀ᶠ z in 𝓝 y, z ∈ localDivisorSupport V f ↔ h z = 0) →
        ∀ v : E, fderiv ℂ h y v ≠ 0 →
          analyticOrderAt (fun t : ℂ ↦ f a.chart (y + t • v)) 0 =
            a.exponents a.selected) := by
  obtain ⟨N, hNo, hpN, _, horder⟩ := gaga21_br_clean_multiplicity
    a.unit_analytic a.unit_ne (fun j ↦ (a.factor_data j).1)
    (fun j ↦ (a.factor_data j).2.1) (fun j ↦ (a.factor_data j).2.2)
    a.coprime a.factorization
  have ha := (a.factor_data a.selected).1
  filter_upwards [hNo.mem_nhds hpN, (hD.1 a.chart).mem_nhds a.mem_chart,
    ha.eventually_analyticAt,
    gaga21_br_eventually_squarefree ha (a.factor_data a.selected).2.1,
    a.factorization.eventually_nhds, gaga21_br_regularSupport_clean hD a]
    with y hyN hyV hya hys hyfac hyclean
  refine ⟨hyV, ?_⟩
  intro hy0 hyr h hh hh0 hhd hz v hv
  have hzh : ∀ᶠ z in 𝓝 y, a.factor z = 0 → h z = 0 := by
    filter_upwards [hz, hyfac, (hD.1 a.chart).mem_nhds hyV] with z hze hzf hzV hza
    apply hze.mp
    apply (spec_mem_localDivisorSupport_iff hD a.chart z hzV).mpr
    rw [hzf]
    have hp : ∏ j, a.factors j z ^ a.exponents j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a.selected)
        (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2) |>.mpr hza)
    rw [hp, mul_zero]
  have has := gaga21_br_reduced_of_regular_containment hya hy0 hys hh hh0 hhd hzh
  exact horder y hyN a.selected hy0 (hyclean hy0 hyr) v
    (gaga21_e2_transverse_associated hh hh0 has hv)

theorem gaga21_e2_compare_near (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
      ∀ b : gaga21_LocalFactorOccurrence V f, b.point = y →
        a.exponents a.selected = b.exponents b.selected := by
  filter_upwards [gaga21_e2_order_near hD a] with y hy
  intro hy0 hyr b hby
  obtain ⟨h, hh, hh0, hhd, hz⟩ := hyr.2
  have hex : ∃ v, fderiv ℂ h y v ≠ 0 := by
    by_contra! hn
    exact hhd (ContinuousLinearMap.ext fun v ↦ hn v)
  obtain ⟨v, hv⟩ := hex
  have hb := (gaga21_e2_order_near hD b).self_of_nhds
  rw [hby] at hb
  have hb0 : b.factor y = 0 := hby ▸ b.selected_zero
  have h1 := hy.2 hy0 hyr h hh hh0 hhd hz v hv
  have h2 := hb.2 hb0 hyr h hh hh0 hhd hz v hv
  have he := gaga21_e2_order_associated (hD.2.2.1 b.chart y hb.1)
    (hD.2.2.2.2 a.chart b.chart y ⟨hy.1, hb.1⟩) v
  exact_mod_cast h1.symm.trans (he.trans h2)

theorem gaga21_e2_occurrence (hD : IsLocalDivisorData U V f)
    {p : E} (hp : p ∈ localDivisorSupport V f) :
    ∃ a : gaga21_LocalFactorOccurrence V f, a.point = p := by
  obtain ⟨i, hpi, hz⟩ := hp
  obtain ⟨k, u, P, m, hu, hu0, hP, hcop, hfac⟩ :=
    gaga21_br_decomposition (hD.2.2.1 i p hpi) hz (hD.2.2.2.1 i p hpi)
  have hp : ∏ j, P j p ^ m j = 0 :=
    (mul_eq_zero.mp (hfac.self_of_nhds.symm.trans hz)).resolve_left hu0
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨⟨i, p, hpi, k, u, P, m, j, hu, hu0, hP, hcop, hfac,
    eq_zero_of_pow_eq_zero hj⟩, rfl⟩

theorem gaga21_e2_multiplicity_function (hD : IsLocalDivisorData U V f) :
    ∃ m : E → ℕ, ∀ a : gaga21_LocalFactorOccurrence V f,
      ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        m y = a.exponents a.selected := by
  classical
  have hex : ∀ y : gaga21_regularSupport V f,
      ∃ a : gaga21_LocalFactorOccurrence V f, a.point = y.1 :=
    fun y ↦ gaga21_e2_occurrence hD y.property.1
  choose c hc using hex
  let m : E → ℕ := fun y ↦ if hy : y ∈ gaga21_regularSupport V f then
    (c ⟨y, hy⟩).exponents (c ⟨y, hy⟩).selected else 0
  refine ⟨m, fun a ↦ ?_⟩
  filter_upwards [gaga21_e2_compare_near hD a] with y hy
  intro hy0 hyr
  simp only [m, dite_eq_left hyr]
  exact (hy hy0 hyr (c ⟨y, hyr⟩) (hc ⟨y, hyr⟩)).symm

theorem gaga21_e2_support_near_regular (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) (hr : a.point ∈ gaga21_regularSupport V f) :
    ∀ᶠ y in 𝓝 a.point, y ∈ localDivisorSupport V f → a.factor y = 0 := by
  classical
  have hclean := (gaga21_br_regularSupport_clean hD a).self_of_nhds a.selected_zero hr
  have hother : ∀ᶠ y in 𝓝 a.point, ∀ j, j ≠ a.selected → a.factors j y ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = a.selected
    · exact Eventually.of_forall fun _ hne ↦ (hne hj).elim
    · exact ((a.factor_data j).1.continuousAt.eventually_ne (hclean j hj)).mono
        fun _ h _ ↦ h
  filter_upwards [a.factorization, a.unit_analytic.continuousAt.eventually_ne a.unit_ne,
    (hD.1 a.chart).mem_nhds a.mem_chart, hother] with y hyfac hyu hyV hyo
  intro hys
  have hz := (spec_mem_localDivisorSupport_iff hD a.chart y hyV).mp hys
  have hp : ∏ j, a.factors j y ^ a.exponents j = 0 :=
    (mul_eq_zero.mp (hyfac.symm.trans hz)).resolve_left hyu
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
  have hj0 := eq_zero_of_pow_eq_zero hj
  by_cases hjs : j = a.selected
  · simpa only [gaga21_LocalFactorOccurrence.factor, hjs] using hj0
  · exact (hyo j hjs hj0).elim

theorem gaga21_e2_locally_constant (hD : IsLocalDivisorData U V f) (m : E → ℕ)
    (hm : ∀ a : gaga21_LocalFactorOccurrence V f,
      ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        m y = a.exponents a.selected)
    {x : E} (hx : x ∈ gaga21_regularSupport V f) :
    ∀ᶠ y in 𝓝 x, y ∈ gaga21_regularSupport V f → m y = m x := by
  obtain ⟨a, ha⟩ := gaga21_e2_occurrence hD hx.1
  subst x
  have hmx := (hm a).self_of_nhds a.selected_zero hx
  filter_upwards [hm a, gaga21_e2_support_near_regular hD a hx] with y hy hz
  intro hyr
  exact (hy (hz hyr.1) hyr).trans hmx.symm

theorem gaga21_e2_regular_zero_in (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) {O : Set E} (hOo : IsOpen O) (hpO : a.point ∈ O) :
    ∃ y ∈ O, a.factor y = 0 ∧ y ∈ gaga21_regularSupport V f := by
  classical
  have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
    eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
  have hdata : ∀ᶠ y in 𝓝 a.point, y ∈ O ∧ (∀ j, AnalyticAt ℂ (a.factors j) y) ∧
      (a.factor y = 0 → fderiv ℂ a.factor y ≠ 0 →
        (∀ j, j ≠ a.selected → a.factors j y ≠ 0) → y ∈ gaga21_regularSupport V f) := by
    filter_upwards [hOo.mem_nhds hpO, han, gaga21_br_regularSupport_of_clean hD a]
      with y hyO hya hyf
    exact ⟨hyO, hya, fun hz hd ho ↦ (hyf hz hd ho).1⟩
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp hdata
  obtain ⟨W, hWo, hpW, hWN, hc, hd⟩ := gaga21_br_regular_locus_within a.point a.factor
    (a.factor_data a.selected).1 (a.factor_data a.selected).2.1 hNo hpN
  let Q (j : Fin a.count) (x : E) : ℂ := if j = a.selected then 1 else a.factors j x
  have hQa : ∀ j, AnalyticOnNhd ℂ (Q j) W := by
    intro j x hx
    by_cases hj : j = a.selected
    · simpa only [Q, ite_eq_left hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : E ↦ (1 : ℂ)) x)
    · simpa only [Q, ite_eq_right hj] using (hN x (hWN hx)).2.1 j
  have hne (j : Fin a.count) :
      {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W | Q j x ≠ 0}.Nonempty := by
    by_cases hj : j = a.selected
    · obtain ⟨x, hx⟩ := hc.1
      exact ⟨x, hx, by simp only [Q, ite_eq_left hj, ne_eq, one_ne_zero, not_false_eq_true]⟩
    · by_contra hn
      have hzero : ∀ x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W,
          a.factors j x = 0 := by
        intro x hx
        by_contra hz
        exact hn ⟨x, hx, by simpa only [Q, ite_eq_right hj] using hz⟩
      have he : ∀ᶠ x in 𝓝 a.point, a.factor x = 0 → a.factors j x = 0 := by
        filter_upwards [hWo.mem_nhds hpW] with x hx hxa
        exact tendsto_nhds_unique_of_frequently_eq ((hN x (hWN hx)).2.1 j).continuousAt
          tendsto_const_nhds ((mem_closure_iff_frequently.mp (hd ⟨hx, hxa⟩)).mono
            fun y hy ↦ hzero y hy)
      obtain ⟨c, hca, hdiv⟩ := gaga21_br_nullstellensatz a.point a.factor (a.factors j)
        (a.factor_data a.selected).1 (a.factor_data j).1
        (a.factor_data a.selected).2.1 he
      exact a.coprime (Ne.symm hj) ⟨a.factor, (fun _ ↦ 1), c,
        (a.factor_data a.selected).1, analyticAt_const, hca, a.selected_zero,
        Eventually.of_forall (fun x ↦ (mul_one (a.factor x)).symm), hdiv⟩
  obtain ⟨hcR, _⟩ := gaga21_br_regular_complement_finite Q hWo
    (fun x hx ↦ (hN x (hWN hx)).2.1 a.selected) hQa hc hne
  obtain ⟨y, hy⟩ := hcR.nonempty
  refine ⟨y, (hN y (hWN hy.1.2)).1, hy.1.1.1, ?_⟩
  apply (hN y (hWN hy.1.2)).2.2 hy.1.1.1 hy.1.1.2
  intro j hj
  simpa only [Q, ite_eq_right hj] using hy.2 j

end MultiplicityComparison

end HodgeLean.Foundations.AnalyticDivisorAlgebraic21
