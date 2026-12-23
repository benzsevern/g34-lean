module

public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-! # Tubes of a locally trivial map over `B × [0, 1]`

The local step of the homotopy invariance of bundles (`bundle_unitInterval_tube`,
`Library/Families/EhresmannTriviality.lean`): for a continuous locally trivial
`pr : Z → B × [0, 1]`, each `b : B` has an open `U ∋ b` such that the part of `Z` over
`U × [0, 1]` is `[0, 1]` times its part over `U × {0}`.
- `TubeUpTo pr U s`: transport maps `Φ` (from time `0` to time `min t s`) and `Ψ` (back to time
  `0`) over `U`, inverse to each other up to time `s`.
- `tubeUpTo_zero`, `tubeUpTo_step`: the invariant at `s = 0`, and its extension from `s` to `s'`
  over `U ∩ V` through one trivialization whose base set contains `V × [s, s']`.
- `tube_of_locallyTrivial`: by compactness of `[0, 1]`
  (`exists_monotone_Icc_subset_open_cover_unitInterval`) and induction over the partition.
- `exists_homeomorph_of_tubeUpTo_one`: the invariant at `s = 1` as a homeomorphism over `U × [0, 1]`.
  -/

noncomputable section

open Set Topology Bundle unitInterval

namespace HodgeLean.Foundations.Library.Families.BundleTube

variable {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]

/-- **Tube up to time `s` over `U`.** `Φ (t, y)` moves a point `y` over `U × {0}` to time `min t s`
over the same point of `U`, `Ψ` moves a point over `U × [0, s]` back to time `0`, both continuous on
their domains, and they are inverse to each other up to time `s`. Source: Husemoller, Fibre Bundles,
3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9 (citation not checked against the text). -/
def TubeUpTo (pr : Z → B × I) (U : Set B) (s : I) : Prop :=
  ∃ Φ : I × Z → Z, ∃ Ψ : Z → Z,
    ContinuousOn Φ (univ ×ˢ {y | (pr y).1 ∈ U ∧ (pr y).2 = 0}) ∧
    ContinuousOn Ψ {z | (pr z).1 ∈ U ∧ (pr z).2 ≤ s} ∧
    (∀ t y, (pr y).1 ∈ U → (pr y).2 = 0 → pr (Φ (t, y)) = ((pr y).1, min t s)) ∧
    (∀ z, (pr z).1 ∈ U → (pr z).2 ≤ s → pr (Ψ z) = ((pr z).1, 0)) ∧
    (∀ t y, (pr y).1 ∈ U → (pr y).2 = 0 → t ≤ s → Ψ (Φ (t, y)) = y) ∧
    (∀ z, (pr z).1 ∈ U → (pr z).2 ≤ s → Φ ((pr z).2, Ψ z) = z)

/-- **The tube up to time `0`.** Both transports are the identity.
Source: definition of `TubeUpTo`. -/
theorem tubeUpTo_zero (pr : Z → B × I) : TubeUpTo pr univ 0 := by
  unfold TubeUpTo
  refine ⟨fun p ↦ p.2, id, continuous_snd.continuousOn, continuous_id.continuousOn,
    fun t y _ hy ↦ ?_, fun z _ hz ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  · show pr y = ((pr y).1, min t 0)
    rw [min_eq_right nonneg', ← hy]
  · show pr z = ((pr z).1, 0)
    rw [← le_antisymm hz nonneg']

/-- **Extending a tube through one trivialization.** If `TubeUpTo pr U s` holds and the base set
of a trivialization `e` of `pr` contains `V × [s, s']`, then `TubeUpTo pr (U ∩ V) s'` holds: past
time `s`, move along the `e`-coordinate of the point reached at time `s`.
Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9 (gluing over
`U × [tᵢ, tᵢ₊₁]`; citation not checked against the text). -/
theorem tubeUpTo_step (pr : Z → B × I) (hpr : Continuous pr) {F : Type*} [TopologicalSpace F]
    (e : Trivialization F pr) {U V : Set B} {s s' : I} (hss : s ≤ s')
    (hbox : ∀ b ∈ V, ∀ t : I, s ≤ t → t ≤ s' → (b, t) ∈ e.baseSet)
    (h : TubeUpTo pr U s) : TubeUpTo pr (U ∩ V) s' := by
  unfold TubeUpTo at h ⊢
  obtain ⟨Φ, Ψ, hΦc, hΨc, hΦp, hΨp, hΨΦ, hΦΨ⟩ := h
  let es : (B × I) × F → Z := fun q ↦ e.toOpenPartialHomeomorph.symm q
  let c : I → I := fun t ↦ max s (min t s')
  have hc1 : ∀ t, s ≤ c t := fun t ↦ le_max_left _ _
  have hc2 : ∀ t, c t ≤ s' := fun t ↦ max_le hss (min_le_right _ _)
  have hcs : c s = s := by
    show max s (min s s') = s
    rw [min_eq_left hss, max_self]
  have hct : ∀ t, ¬ t ≤ s → t ≤ s' → c t = t := fun t ht ht' ↦ by
    show max s (min t s') = t
    rw [min_eq_left ht', max_eq_right (le_of_lt (not_le.1 ht))]
  have hcmin : ∀ t, ¬ t ≤ s → c t = min t s' := fun t ht ↦
    max_eq_right (le_min (le_of_lt (not_le.1 ht)) hss)
  -- the point reached at time `s` lies in the source of `e`
  have hΦs : ∀ y, (pr y).1 ∈ U → (pr y).2 = 0 → pr (Φ (s, y)) = ((pr y).1, s) := fun y hU h0 ↦ by
    rw [hΦp s y hU h0, min_self]
  have hsrc : ∀ y, (pr y).1 ∈ U ∩ V → (pr y).2 = 0 → Φ (s, y) ∈ e.source := fun y hy h0 ↦ by
    rw [e.mem_source, hΦs y hy.1 h0]
    exact hbox _ hy.2 s le_rfl hss
  have hsrcz : ∀ z, (pr z).1 ∈ V → s ≤ (pr z).2 → (pr z).2 ≤ s' → z ∈ e.source :=
    fun z hV h1 h2 ↦ e.mem_source.2 (by rw [← Prod.mk.eta (p := pr z)]; exact hbox _ hV _ h1 h2)
  have hes : ∀ b t f, b ∈ V → s ≤ t → t ≤ s' → pr (es ((b, t), f)) = (b, t) :=
    fun b t f hb h1 h2 ↦ e.proj_symm_apply' (hbox b hb t h1 h2)
  have hees : ∀ b t f, b ∈ V → s ≤ t → t ≤ s' → e (es ((b, t), f)) = ((b, t), f) :=
    fun b t f hb h1 h2 ↦ e.apply_symm_apply' (hbox b hb t h1 h2)
  have hese : ∀ z, z ∈ e.source → es (pr z, (e z).2) = z := fun z hz ↦ e.symm_apply_mk_proj hz
  let G : I × Z → Z := fun p ↦ es (((pr p.2).1, c p.1), (e (Φ (s, p.2))).2)
  let H : Z → Z := fun z ↦ es (((pr z).1, s), (e z).2)
  let Φ' : I × Z → Z := fun p ↦ if p.1 ≤ s then Φ p else G p
  let Ψ' : Z → Z := fun z ↦ if (pr z).2 ≤ s then Ψ z else Ψ (H z)
  have hcont_c : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  refine ⟨Φ', Ψ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity of `Φ'`
    rw [continuousOn_iff_continuous_restrict]
    have hW : ∀ w : ↥((univ : Set I) ×ˢ {y | (pr y).1 ∈ U ∩ V ∧ (pr y).2 = 0}),
        (pr w.1.2).1 ∈ U ∩ V ∧ (pr w.1.2).2 = 0 := fun w ↦ w.2.2
    have hΦw : Continuous fun w : ↥((univ : Set I) ×ˢ {y | (pr y).1 ∈ U ∩ V ∧ (pr y).2 = 0}) ↦ Φ w.1 :=
      hΦc.comp_continuous continuous_subtype_val fun w ↦ ⟨mem_univ _, (hW w).1.1, (hW w).2⟩
    have hΦsw : Continuous fun w : ↥((univ : Set I) ×ˢ {y | (pr y).1 ∈ U ∩ V ∧ (pr y).2 = 0}) ↦
        Φ (s, w.1.2) :=
      hΦc.comp_continuous (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
        fun w ↦ ⟨mem_univ _, (hW w).1.1, (hW w).2⟩
    have heΦ : Continuous fun w : ↥((univ : Set I) ×ˢ {y | (pr y).1 ∈ U ∩ V ∧ (pr y).2 = 0}) ↦
        e (Φ (s, w.1.2)) :=
      e.toOpenPartialHomeomorph.continuousOn.comp_continuous hΦsw fun w ↦ hsrc _ (hW w).1 (hW w).2
    have hGw : Continuous fun w : ↥((univ : Set I) ×ˢ {y | (pr y).1 ∈ U ∩ V ∧ (pr y).2 = 0}) ↦ G w.1 :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        ((((continuous_fst.comp hpr).comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (hcont_c.comp (continuous_fst.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp heΦ))
        fun w ↦ e.mem_target.2 (hbox _ (hW w).1.2 _ (hc1 _) (hc2 _))
    refine Continuous.if_le hΦw hGw (continuous_fst.comp continuous_subtype_val)
      continuous_const fun w hw ↦ ?_
    change w.1.1 = s at hw
    have hy := hW w
    show Φ w.1 = es (((pr w.1.2).1, c w.1.1), (e (Φ (s, w.1.2))).2)
    calc Φ w.1 = Φ (s, w.1.2) := congrArg Φ (Prod.ext hw rfl)
      _ = es (((pr w.1.2).1, c w.1.1), (e (Φ (s, w.1.2))).2) := by
        rw [hw, hcs, ← hΦs _ hy.1.1 hy.2, hese _ (hsrc _ hy.1 hy.2)]
  · -- continuity of `Ψ'`
    rw [continuousOn_iff_continuous_restrict]
    have hD : ∀ w : ↥{z | (pr z).1 ∈ U ∩ V ∧ (pr z).2 ≤ s'},
        (pr w.1).1 ∈ U ∩ V ∧ (pr w.1).2 ≤ s' := fun w ↦ w.2
    have htime : Continuous fun w : ↥{z | (pr z).1 ∈ U ∩ V ∧ (pr z).2 ≤ s'} ↦ (pr w.1).2 :=
      (continuous_snd.comp hpr).comp continuous_subtype_val
    refine continuous_if_le htime continuous_const ?_ ?_ fun w hw ↦ ?_
    · exact hΨc.comp continuous_subtype_val.continuousOn fun w hw ↦ ⟨(hD w).1.1, hw⟩
    · have heH : ContinuousOn (fun w : ↥{z | (pr z).1 ∈ U ∩ V ∧ (pr z).2 ≤ s'} ↦ e w.1)
          {w | s ≤ (pr w.1).2} :=
        e.toOpenPartialHomeomorph.continuousOn.comp continuous_subtype_val.continuousOn fun w hw ↦
          hsrcz _ (hD w).1.2 hw (hD w).2
      have hHc : ContinuousOn (fun w : ↥{z | (pr z).1 ∈ U ∩ V ∧ (pr z).2 ≤ s'} ↦ H w.1)
          {w | s ≤ (pr w.1).2} :=
        e.toOpenPartialHomeomorph.continuousOn_symm.comp
          (((((continuous_fst.comp hpr).comp continuous_subtype_val).prodMk
            continuous_const).continuousOn).prodMk (continuous_snd.comp_continuousOn heH))
          fun w _ ↦ e.mem_target.2 (hbox _ (hD w).1.2 s le_rfl hss)
      refine hΨc.comp hHc fun w _ ↦ ?_
      show (pr (H w.1)).1 ∈ U ∧ (pr (H w.1)).2 ≤ s
      rw [hes _ _ _ (hD w).1.2 le_rfl hss]
      exact ⟨(hD w).1.1, le_rfl⟩
    · change (pr w.1).2 = s at hw
      show Ψ w.1 = Ψ (H w.1)
      have hz : pr w.1 = ((pr w.1).1, s) := Prod.ext rfl hw
      show Ψ w.1 = Ψ (es (((pr w.1).1, s), (e w.1).2))
      rw [← hz, hese _ (hsrcz _ (hD w).1.2 hw.ge (hD w).2)]
  · -- `Φ'` moves time to `min t s'`
    intro t y hy h0
    by_cases ht : t ≤ s
    · show pr (if t ≤ s then Φ (t, y) else G (t, y)) = _
      rw [if_pos ht, hΦp t y hy.1 h0, min_eq_left ht, min_eq_left (ht.trans hss)]
    · show pr (if t ≤ s then Φ (t, y) else G (t, y)) = _
      rw [if_neg ht]
      show pr (es (((pr y).1, c t), (e (Φ (s, y))).2)) = _
      rw [hes _ _ _ hy.2 (hc1 t) (hc2 t), hcmin t ht]
  · -- `Ψ'` moves back to time `0`
    intro z hz hz'
    by_cases ht : (pr z).2 ≤ s
    · show pr (if (pr z).2 ≤ s then Ψ z else Ψ (H z)) = _
      rw [if_pos ht, hΨp z hz.1 ht]
    · show pr (if (pr z).2 ≤ s then Ψ z else Ψ (H z)) = _
      rw [if_neg ht]
      have hH : pr (H z) = ((pr z).1, s) := hes _ _ _ hz.2 le_rfl hss
      have h1 : (pr (H z)).1 ∈ U := by rw [hH]; exact hz.1
      have h2 : (pr (H z)).2 ≤ s := by rw [hH]
      rw [hΨp _ h1 h2, hH]
  · -- `Ψ' ∘ Φ' = id` up to time `s'`
    intro t y hy h0 hts
    by_cases ht : t ≤ s
    · have hpt : pr (Φ (t, y)) = ((pr y).1, t) := by rw [hΦp t y hy.1 h0, min_eq_left ht]
      show (if (pr (if t ≤ s then Φ (t, y) else G (t, y))).2 ≤ s then
          Ψ (if t ≤ s then Φ (t, y) else G (t, y))
        else Ψ (H (if t ≤ s then Φ (t, y) else G (t, y)))) = y
      rw [if_pos ht, hpt, if_pos ht]
      exact hΨΦ t y hy.1 h0 ht
    · have hpG : pr (G (t, y)) = ((pr y).1, t) := by
        show pr (es (((pr y).1, c t), (e (Φ (s, y))).2)) = _
        rw [hes _ _ _ hy.2 (hc1 t) (hc2 t), hct t ht hts]
      show (if (pr (if t ≤ s then Φ (t, y) else G (t, y))).2 ≤ s then
          Ψ (if t ≤ s then Φ (t, y) else G (t, y))
        else Ψ (H (if t ≤ s then Φ (t, y) else G (t, y)))) = y
      rw [if_neg ht, hpG, if_neg ht]
      have heG : (e (G (t, y))).2 = (e (Φ (s, y))).2 := by
        show (e (es (((pr y).1, c t), (e (Φ (s, y))).2))).2 = _
        rw [hees _ _ _ hy.2 (hc1 t) (hc2 t)]
      have hHG : H (G (t, y)) = Φ (s, y) := by
        show es (((pr (G (t, y))).1, s), (e (G (t, y))).2) = _
        rw [heG, hpG, ← hΦs y hy.1 h0, hese _ (hsrc y hy h0)]
      rw [hHG]
      exact hΨΦ s y hy.1 h0 le_rfl
  · -- `Φ' ∘ Ψ' = id` up to time `s'`
    intro z hz hz'
    by_cases ht : (pr z).2 ≤ s
    · show (if (pr z).2 ≤ s then Φ ((pr z).2, if (pr z).2 ≤ s then Ψ z else Ψ (H z))
        else G ((pr z).2, if (pr z).2 ≤ s then Ψ z else Ψ (H z))) = z
      rw [if_pos ht, if_pos ht]
      exact hΦΨ z hz.1 ht
    · show (if (pr z).2 ≤ s then Φ ((pr z).2, if (pr z).2 ≤ s then Ψ z else Ψ (H z))
        else G ((pr z).2, if (pr z).2 ≤ s then Ψ z else Ψ (H z))) = z
      rw [if_neg ht, if_neg ht]
      have hH : pr (H z) = ((pr z).1, s) := hes _ _ _ hz.2 le_rfl hss
      have h1 : (pr (H z)).1 ∈ U := by rw [hH]; exact hz.1
      have h2 : (pr (H z)).2 ≤ s := by rw [hH]
      have hΨH : pr (Ψ (H z)) = ((pr z).1, 0) := by rw [hΨp _ h1 h2, hH]
      have hΦH : Φ (s, Ψ (H z)) = H z := by
        have := hΦΨ (H z) h1 h2
        rwa [hH] at this
      have heH : (e (H z)).2 = (e z).2 := by
        show (e (es (((pr z).1, s), (e z).2))).2 = _
        rw [hees _ _ _ hz.2 le_rfl hss]
      show es (((pr (Ψ (H z))).1, c (pr z).2), (e (Φ (s, Ψ (H z)))).2) = z
      have hΨH1 : (pr (Ψ (H z))).1 = (pr z).1 := by rw [hΨH]
      rw [hΦH, heH, hΨH1, hct _ ht hz', Prod.mk.eta]
      exact hese z (hsrcz z hz.2 (le_of_lt (not_le.1 ht)) hz')

/-- **Tubes from local triviality.** For a continuous locally trivial `pr : Z → B × [0, 1]`, every
`b` has an open `U ∋ b` with `TubeUpTo pr U 1`: cover `{b} × [0, 1]` by boxes inside base sets of
trivializations, refine to a partition `0 = τ₀ ≤ τ₁ ≤ …` of `[0, 1]` by compactness, and extend the
tube one interval at a time (`tubeUpTo_step`). Source: Husemoller, Fibre Bundles, 3rd ed. (1994),
Ch. 4, §9, proof of Theorem 9.9 (citation not checked against the text); Mathlib
`exists_monotone_Icc_subset_open_cover_unitInterval`. -/
theorem tube_of_locallyTrivial (pr : Z → B × I) (hpr : Continuous pr)
    (hloc : ∀ x, ∃ e : Trivialization (pr ⁻¹' {x}) pr, x ∈ e.baseSet) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ TubeUpTo pr U 1 := by
  choose e he using hloc
  have hbox : ∀ t : I, ∃ V : Set B, ∃ W : Set I, IsOpen V ∧ IsOpen W ∧ b ∈ V ∧ t ∈ W ∧
      V ×ˢ W ⊆ (e (b, t)).baseSet := fun t ↦
    isOpen_prod_iff.1 (e (b, t)).open_baseSet b t (he (b, t))
  choose V W hV hW hbV htW hVW using hbox
  obtain ⟨τ, hτ0, hτmono, ⟨N, hN⟩, hτc⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hW fun t _ ↦ mem_iUnion.2 ⟨t, htW t⟩
  choose i hi using hτc
  let U : ℕ → Set B := fun n ↦ Nat.rec univ (fun k Uk ↦ Uk ∩ V (i k)) n
  have key : ∀ n, IsOpen (U n) ∧ b ∈ U n ∧ TubeUpTo pr (U n) (τ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨isOpen_univ, mem_univ b, ?_⟩
      rw [hτ0]
      exact tubeUpTo_zero pr
    | succ n ih =>
      refine ⟨ih.1.inter (hV _), ⟨ih.2.1, hbV _⟩, ?_⟩
      exact tubeUpTo_step pr hpr (e (b, i n)) (hτmono n.le_succ)
        (fun b' hb' t h1 h2 ↦ hVW _ ⟨hb', hi n ⟨h1, h2⟩⟩) ih.2.2
  obtain ⟨h1, h2, h3⟩ := key N
  rw [hN N le_rfl] at h3
  exact ⟨U N, h1, h2, h3⟩

/-- **A tube up to time `1` is a product.** `TubeUpTo pr U 1` gives a homeomorphism from
`[0, 1]` times the part of `Z` over `U × {0}` to the part of `Z` over `U × [0, 1]`, over
`U × [0, 1]`.
Source: definition of `TubeUpTo`. -/
theorem exists_homeomorph_of_tubeUpTo_one (pr : Z → B × I) (hpr : Continuous pr) {U : Set B}
    (h : TubeUpTo pr U 1) :
    ∃ Φ : I × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U},
      ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) := by
  unfold TubeUpTo at h
  obtain ⟨Φ, Ψ, hΦc, hΨc, hΦp, hΨp, hΨΦ, hΦΨ⟩ := h
  have hΦp' : ∀ t (y : {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0}),
      pr (Φ (t, y.1)) = ((pr y.1).1, t) := fun t y ↦ by
    rw [hΦp t y.1 y.2.1 y.2.2, min_eq_left le_one']
  have hΨp' : ∀ z : {z : Z // (pr z).1 ∈ U}, pr (Ψ z.1) = ((pr z.1).1, 0) := fun z ↦
    hΨp z.1 z.2 le_one'
  have hm1 : ∀ p : I × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0}, (pr (Φ (p.1, p.2.1))).1 ∈ U :=
    fun p ↦ by rw [hΦp' p.1 p.2]; exact p.2.2.1
  have hm2 : ∀ z : {z : Z // (pr z).1 ∈ U}, (pr (Ψ z.1)).1 ∈ U ∧ (pr (Ψ z.1)).2 = 0 :=
    fun z ↦ by rw [hΨp' z]; exact ⟨z.2, rfl⟩
  let T : I × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U} :=
    { toFun := fun p ↦ ⟨Φ (p.1, p.2.1), hm1 p⟩
      invFun := fun z ↦ ((pr z.1).2, ⟨Ψ z.1, hm2 z⟩)
      left_inv := fun p ↦ Prod.ext (by
          show (pr (Φ (p.1, p.2.1))).2 = p.1
          rw [hΦp' p.1 p.2])
        (Subtype.ext (hΨΦ p.1 p.2.1 p.2.2.1 p.2.2.2 le_one'))
      right_inv := fun z ↦ Subtype.ext (hΦΨ z.1 z.2 le_one')
      continuous_toFun :=
        (hΦc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun p ↦ ⟨mem_univ _, p.2.2⟩).subtype_mk hm1
      continuous_invFun :=
        ((continuous_snd.comp hpr).comp continuous_subtype_val).prodMk
          ((hΨc.comp_continuous continuous_subtype_val fun z ↦ ⟨z.2, le_one'⟩).subtype_mk hm2) }
  exact ⟨T, fun t z ↦ hΦp' t z⟩

end HodgeLean.Foundations.Library.Families.BundleTube
