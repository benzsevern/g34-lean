module

public import HodgeLean.Foundations.Program.HolomorphicODE
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Recognition of a parameter-dependent exponential germ

The holomorphic local flow of a group law is recognized by its fibrewise infinitesimal
generator and the doubling law. The ordinary differential equation is solved on a common
time disc after restricting the initial velocity.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace HodgeLean.Foundations.Library.Families.RelativeExponentialGerm

open HodgeLean.Foundations.Program

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem parameterVelocityFlow {D : P × V → V →L[ℂ] V} {p₀ : P}
    {S : ℝ} (hS : 0 < S)
    (hDS : AnalyticOnNhd ℂ D (ball p₀ S ×ˢ ball 0 S))
    {N : ℝ} (hN : 0 < N) (hbound : ∀ p ∈ ball p₀ S ×ˢ ball 0 S, ‖D p‖ ≤ N) :
    ∃ δ > 0, δ ≤ S ∧ ∃ F : (P × V) × (ℂ × V) → V,
      AnalyticOnNhd ℂ F (ball (p₀, 0) δ ×ˢ (ball 0 2 ×ˢ ball 0 (S / 2))) ∧
      ∀ p ∈ ball (p₀, 0) δ, F (p, (0, 0)) = 0 ∧
        MapsTo (fun t ↦ F (p, (t, 0))) (ball 0 2) (ball 0 S) ∧
        ∀ t ∈ ball 0 2, HasDerivAt (fun u ↦ F (p, (u, 0))) (D (p.1, F (p, (t, 0))) p.2) t := by
  let δ := min S (S / (16 * N))
  have hδ : 0 < δ := lt_min hS (div_pos hS (mul_pos (by norm_num) hN))
  have hδS : δ ≤ S := min_le_left _ _
  let A (q : (P × V) × (ℂ × V)) := D (q.1.1, q.2.2) q.1.2
  have hball (p : P × V) (hp : p ∈ ball (p₀, 0) δ) :
      p ∈ ball p₀ δ ×ˢ ball 0 δ := by
    rwa [ball_prod_same]
  have hA : AnalyticOnNhd ℂ A (ball (p₀, 0) δ ×ˢ (ball 0 2 ×ˢ ball 0 S)) := by
    intro q hq
    have hbase := ball_subset_ball hδS (hball q.1 hq.1).1
    have hDq := hDS (q.1.1, q.2.2) ⟨hbase, hq.2.2⟩
    have hπ : AnalyticAt ℂ (fun q : (P × V) × (ℂ × V) ↦ (q.1.1, q.2.2)) q :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
    have hv : AnalyticAt ℂ (fun q : (P × V) × (ℂ × V) ↦ q.1.2) q :=
      analyticAt_snd.comp analyticAt_fst
    have heval : AnalyticAt ℂ (fun p : V × (V →L[ℂ] V) ↦ p.2 p.1)
        (q.1.2, D (q.1.1, q.2.2)) :=
      (ContinuousLinearMap.apply ℂ V : V →L[ℂ] (V →L[ℂ] V) →L[ℂ] V).analyticAt_bilinear _
    have hDπ : AnalyticAt ℂ (fun p : (P × V) × (ℂ × V) ↦ D (p.1.1, p.2.2)) q :=
      hDq.comp (f := fun p : (P × V) × (ℂ × V) ↦ (p.1.1, p.2.2)) hπ
    exact heval.comp (f := fun p : (P × V) × (ℂ × V) ↦ (p.1.2, D (p.1.1, p.2.2)))
      (hv.prod hDπ)
  have hA_bound (q) (hq : q ∈ ball (p₀, 0) δ ×ˢ (ball (0 : ℂ) 2 ×ˢ ball 0 S)) :
      ‖A q‖ ≤ S / 16 := by
    have hqv := (hball q.1 hq.1).2
    have hv' : ‖q.1.2‖ ≤ S / (16 * N) :=
      ((mem_ball_zero_iff.mp hqv).le).trans (min_le_right _ _)
    have hb := hbound (q.1.1, q.2.2)
      ⟨ball_subset_ball hδS (hball q.1 hq.1).1, hq.2.2⟩
    calc
      ‖A q‖ ≤ ‖D (q.1.1, q.2.2)‖ * ‖q.1.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * (S / (16 * N)) := mul_le_mul hb hv' (norm_nonneg _) hN.le
      _ = S / 16 := by field_simp
  obtain ⟨F, hF, hsol⟩ := b65_local_parameter_solution (c := (0 : ℂ)) (y := (0 : V))
    (r := 2) (M := S / 16) (K := 1 / 2) isOpen_ball (by norm_num) hS
    (by positivity) (by linarith) (by norm_num) (by norm_num)
    (by field_simp; linarith) hA hA_bound
  exact ⟨δ, hδ, hδS, F, hF, fun p hp ↦ hsol p hp 0 (mem_ball_self (by positivity))⟩

omit [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] in
private theorem agrees_near_zero
    {D : P × V → V →L[ℂ] V} {p : P} {v : V} {S : ℝ} (hS : 0 < S)
    (hD : AnalyticOnNhd ℂ (fun q : ℂ × V ↦ D (p, q.2) v) (ball 0 2 ×ˢ ball 0 S))
    {f g : ℂ → V} (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hfc : ContinuousAt f 0)
    (hfd : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt f (D (p, f t) v) t)
    (hgm : MapsTo g (ball 0 2) (ball 0 S))
    (hgd : ∀ t ∈ ball (0 : ℂ) 2, HasDerivAt g (D (p, g t) v) t) :
    f =ᶠ[𝓝 (0 : ℂ)] g := by
  have hmap : ∀ᶠ t in 𝓝 (0 : ℂ), f t ∈ ball (0 : V) S :=
    hfc.tendsto.eventually (hf0.symm ▸ ball_mem_nhds 0 hS)
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp
    (hmap.and (hfd.and (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 2))))
  have hsub : ball (0 : ℂ) r ⊆ ball 0 2 := fun t ht ↦ (hsmall ht).2.2
  exact mem_of_superset (ball_mem_nhds 0 hr)
    (b65_holomorphic_ode_unique V (fun q : ℂ × V ↦ D (p, q.2) v) 0 0 r S hr hS
      (hD.mono (Set.prod_mono hsub subset_rfl)) f g hf0 hg0
      (fun t ht ↦ (hsmall ht).1) (fun t ht ↦ hgm (hsub ht))
      (fun t ht ↦ (hsmall ht).2.1) (fun t ht ↦ hgd t (hsub ht)))

private theorem all_times_of_halving {Q : ℂ → Prop}
    (hzero : ∀ᶠ t in 𝓝 (0 : ℂ), Q t)
    (hstep : ∀ t ∈ ball (0 : ℂ) 2, Q ((1 / 2 : ℂ) * t) → Q t) :
    ∀ t ∈ ball (0 : ℂ) 2, Q t := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_one]
    norm_num
  have hhalf (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : (1 / 2 : ℂ) * t ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_mul, hnorm]
    linarith [mem_ball_zero_iff.mp ht]
  have hs (n : ℕ) (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) :
      Q ((1 / 2 : ℂ) ^ n * t) → Q t := by
    induction n generalizing t with
    | zero =>
        simpa only [pow_zero, one_mul] using (fun h : Q t ↦ h)
    | succ n ih =>
        intro h
        apply hstep t ht
        apply ih _ (hhalf t ht)
        simpa only [pow_succ, mul_assoc] using h
  intro t ht
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * t) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1 / 2 : ℂ)‖ < 1 by rw [hnorm]; norm_num)).mul_const t
  obtain ⟨n, hn⟩ := (htend.eventually hzero).exists
  exact hs n t ht hn

/-- A fibrewise normalized exponential which solves the invariant differential equation and satisfies the local group
law is jointly analytic at the zero section. The relation records that the exponential lands in the chart and has the
specified coordinate. Its doubling law extends the fibrewise comparison from a germ in time to the common flow disc.
Source: Hille, *Ordinary Differential Equations in the Complex Domain* (1976), §2.3 (citation not checked against the
text); Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005), §7.1 (checked against source in
the relative exponential specification). -/
theorem analyticAt_of_flow_and_doubling
    {D : P × V → V →L[ℂ] V} {law : P × (V × V) → V} {φ : P × V → V}
    {R : P → V → V → Prop} {p₀ : P}
    (hD : AnalyticAt ℂ D (p₀, 0)) (hLaw : AnalyticAt ℂ law (p₀, (0, 0)))
    (hzero : ∀ p, φ (p, 0) = 0)
    (hder : ∀ᶠ p in 𝓝 p₀, ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ ↦ φ (p, u • v)) (D (p, φ (p, t • v)) v) t)
    (hRel : ∀ p v, ∀ᶠ t in 𝓝 (0 : ℂ), R p (t • v) (φ (p, t • v)))
    (hfun : ∀ p v x, R p v x → φ (p, v) = x)
    (hdouble : ∀ᶠ q : P × V in 𝓝 (p₀, 0),
      ∀ v, R q.1 v q.2 → R q.1 (v + v) (law (q.1, (q.2, q.2)))) :
    AnalyticAt ℂ φ (p₀, 0) ∧ ∀ᶠ q in 𝓝 (p₀, 0), R q.1 q.2 (φ q) := by
  let N := ‖D (p₀, (0 : V))‖ + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hbound : ∀ᶠ q in 𝓝 (p₀, (0 : V)), ‖D q‖ < N :=
    hD.continuousAt.norm.eventually_lt continuousAt_const (by dsimp [N]; linarith)
  have hlaw : ∀ᶠ q : P × V in 𝓝 (p₀, 0), AnalyticAt ℂ law (q.1, (q.2, q.2)) := by
    have hT : Tendsto (fun q : P × V ↦ (q.1, (q.2, q.2))) (𝓝 (p₀, 0)) (𝓝 (p₀, (0, 0))) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).continuousAt
    exact hT.eventually hLaw.eventually_analyticAt
  obtain ⟨S, hS, hball⟩ := Metric.mem_nhds_iff.mp
    (hD.eventually_analyticAt.and (hbound.and (hlaw.and
      (hdouble.and ((continuous_fst.tendsto (p₀, (0 : V))).eventually hder)))))
  have hDS : AnalyticOnNhd ℂ D (ball p₀ S ×ˢ ball 0 S) := by
    rw [ball_prod_same]
    exact fun q hq ↦ (hball hq).1
  have hBS (q) (hq : q ∈ ball p₀ S ×ˢ ball (0 : V) S) : ‖D q‖ ≤ N := by
    rw [ball_prod_same] at hq
    exact (hball hq).2.1.le
  obtain ⟨δ, hδ, hδS, F, hF, hsol⟩ := parameterVelocityFlow hS hDS hN hBS
  let f (q : P × V) := F (q, (1, 0))
  have hone : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, norm_one]; norm_num
  have hf : AnalyticAt ℂ f (p₀, 0) :=
    (hF _ ⟨mem_ball_self hδ, hone, mem_ball_self (half_pos hS)⟩).comp
      (analyticAt_id.prod analyticAt_const)
  have hboth : ∀ᶠ q in 𝓝 (p₀, 0), f q = φ q ∧ R q.1 q.2 (φ q) := by
    filter_upwards [ball_mem_nhds (p₀, (0 : V)) hδ] with q hq
    let g (t : ℂ) := F (q, (t, 0))
    have hg : AnalyticOnNhd ℂ g (ball 0 2) := fun t ht ↦
      (hF _ ⟨hq, ht, mem_ball_self (half_pos hS)⟩).comp
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    obtain ⟨hg0, hgm, hgd⟩ := hsol q hq
    have hqS : q.1 ∈ ball p₀ S := by
      have hq' : q ∈ ball p₀ δ ×ˢ ball (0 : V) δ := by
        rw [ball_prod_same]
        exact hq
      exact ball_subset_ball hδS hq'.1
    have hparam : AnalyticOnNhd ℂ (fun w : ℂ × V ↦ D (q.1, w.2) q.2)
        (ball 0 2 ×ˢ ball 0 S) := by
      intro w hw
      have hπ : AnalyticAt ℂ (fun z : ℂ × V ↦ (q.1, z.2)) w :=
        analyticAt_const.prod analyticAt_snd
      have hDπ : AnalyticAt ℂ (fun z : ℂ × V ↦ D (q.1, z.2)) w :=
        (hDS (q.1, w.2) ⟨hqS, hw.2⟩).comp (f := fun z : ℂ × V ↦ (q.1, z.2)) hπ
      exact ((ContinuousLinearMap.apply ℂ V q.2).analyticAt _).comp hDπ
    have hqS' : q ∈ ball (p₀, (0 : V)) S := ball_subset_ball hδS hq
    have hder' := (hball hqS').2.2.2.2 q.2
    have hcmp := agrees_near_zero hS hparam (by simpa only [zero_smul] using hzero q.1) hg0
      hder'.self_of_nhds.continuousAt hder' hgm hgd
    have hrel : ∀ᶠ t in 𝓝 (0 : ℂ), R q.1 (t • q.2) (g t) := by
      filter_upwards [hcmp, hRel q.1 q.2] with t hc ht
      change φ (q.1, t • q.2) = g t at hc
      rw [← hc]
      exact ht
    let half (t : ℂ) : ℂ := (1 / 2 : ℂ) * t
    have hlin (t : ℂ) : AnalyticAt ℂ half t := analyticAt_const.mul analyticAt_id
    have htend : Tendsto half (𝓝 0) (𝓝 0) := by
      simpa only [half, mul_zero] using (hlin 0).continuousAt.tendsto
    have hhalf (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : half t ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff]
      change ‖(1 / 2 : ℂ) * t‖ < 2
      rw [norm_mul, norm_div, norm_one]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith [mem_ball_zero_iff.mp ht]
    have htwice (t : ℂ) : half t • q.2 + half t • q.2 = t • q.2 := by
      rw [← add_smul]
      congr 1
      dsimp only [half]
      ring
    have hLawG : AnalyticOnNhd ℂ (fun t ↦ law (q.1, (g (half t), g (half t)))) (ball 0 2) := by
      intro t ht
      have hp : (q.1, g (half t)) ∈ ball (p₀, (0 : V)) S := by
        rw [← ball_prod_same]
        exact ⟨hqS, hgm (hhalf t ht)⟩
      have ha := (hg _ (hhalf t ht)).comp (hlin t)
      have hπ : AnalyticAt ℂ (fun u : ℂ ↦ (q.1, (g (half u), g (half u)))) t :=
        analyticAt_const.prod (ha.prod ha)
      exact ((hball hp).2.2.1).comp (f := fun u : ℂ ↦ (q.1, (g (half u), g (half u)))) hπ
    have hrec : EqOn g (fun t ↦ law (q.1, (g (half t), g (half t)))) (ball 0 2) := by
      apply hg.eqOn_of_preconnected_of_eventuallyEq hLawG isPreconnected_ball (mem_ball_self (by norm_num))
      filter_upwards [hrel, htend.eventually hrel, htend.eventually (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 2))]
        with t ht hh hsmall
      have hp : (q.1, g (half t)) ∈ ball (p₀, (0 : V)) S := by
        rw [← ball_prod_same]
        exact ⟨hqS, hgm hsmall⟩
      have hd := (hball hp).2.2.2.1 (half t • q.2) hh
      rw [htwice] at hd
      exact (hfun _ _ _ ht).symm.trans (hfun _ _ _ hd)
    have hRall : ∀ t ∈ ball (0 : ℂ) 2, R q.1 (t • q.2) (g t) := by
      apply all_times_of_halving hrel
      intro t ht h
      have hp : (q.1, g (half t)) ∈ ball (p₀, (0 : V)) S := by
        rw [← ball_prod_same]
        exact ⟨hqS, hgm (hhalf t ht)⟩
      have hd := (hball hp).2.2.2.1 (half t • q.2) h
      change R q.1 (half t • q.2 + half t • q.2) (law (q.1, (g (half t), g (half t)))) at hd
      have he : g t = law (q.1, (g (half t), g (half t))) := hrec ht
      rw [htwice, ← he] at hd
      exact hd
    have hmatch := hRall 1 hone
    rw [one_smul] at hmatch
    have heq : φ q = g 1 := hfun _ _ _ hmatch
    refine ⟨heq.symm, ?_⟩
    rw [heq]
    exact hmatch
  exact ⟨hf.congr (hboth.mono fun _ h ↦ h.1), hboth.mono fun _ h ↦ h.2⟩

#print axioms analyticAt_of_flow_and_doubling

end HodgeLean.Foundations.Library.Families.RelativeExponentialGerm
