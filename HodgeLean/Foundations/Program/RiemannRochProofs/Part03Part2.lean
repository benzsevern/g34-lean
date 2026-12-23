module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part03Part1

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochTop: equivariant power coordinates give lifts of positive target-coordinate circles. -/
lemma RiemannRochTop_power_coordinate_circle_lift
    {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [MulAction G X]
    (e : OpenPartialHomeomorph X ℂ) (d : OpenPartialHomeomorph Y ℂ) (f : X → Y)
    (k : G) (n : ℕ) (hn : 0 < n) (h0 : (0 : ℂ) ∈ e.target)
    (hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), f (e.symm z) ∈ d.source)
    (hrot : ∀ᶠ z in 𝓝 (0 : ℂ),
      e.symm (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) * z) = k • e.symm z)
    (hpow : ∀ᶠ z in 𝓝 (0 : ℂ), d (f (e.symm z)) = z ^ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ, ‖v‖ < r → v ≠ 0 →
      ∃ Γ : C(unitInterval, X), Γ 0 = e.symm v ∧ Γ 1 = k • Γ 0 ∧
        ∀ t, Γ t ∈ e.source ∧ f (Γ t) ∈ d.source ∧
          d (f (Γ t)) = Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * v ^ n ∧
          Γ t ≠ e.symm 0 := by
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ f (e.symm z) ∈ d.source ∧
      e.symm (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) * z) = k • e.symm z ∧
      d (f (e.symm z)) = z ^ n := by
    filter_upwards [e.open_target.mem_nhds h0, hsrc, hrot, hpow] with z hz hs hr hp
    exact ⟨hz, hs, hr, hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨r, hr, ?_⟩
  intro v hv hv0
  let q : unitInterval → ℂ := fun t ↦
    Complex.exp ((((t : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) * v
  have hq : Continuous q := by fun_prop
  have hqb : ∀ t, q t ∈ Metric.ball 0 r := by
    intro t
    simpa only [Metric.mem_ball, dist_zero_right, q, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul] using hv
  let Γ : C(unitInterval, X) := ⟨e.symm ∘ q,
    e.continuousOn_invFun.comp_continuous hq (fun t ↦ (hball _ (hqb t)).1)⟩
  have hΓ0 : Γ 0 = e.symm v := by simp [Γ, q]
  refine ⟨Γ, hΓ0, ?_, ?_⟩
  · rw [hΓ0]
    have hθ : ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I / (n : ℂ) := by push_cast; ring
    have hvb : v ∈ Metric.ball (0 : ℂ) r := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    change e.symm (q 1) = k • e.symm v
    simp only [q, Set.Icc.coe_one, one_mul, hθ]
    exact (hball v hvb).2.2.1
  · intro t
    refine ⟨e.map_target (hball _ (hqb t)).1, (hball _ (hqb t)).2.1, ?_, ?_⟩
    · change d (f (e.symm (q t))) = _
      rw [(hball _ (hqb t)).2.2.2]
      exact RiemannRochTop_circular_arc_power n hn t v
    · intro heq
      have hz : q t = 0 := by
        calc
          q t = e (Γ t) := (e.right_inv (hball _ (hqb t)).1).symm
          _ = e (e.symm 0) := congrArg e heq
          _ = 0 := e.right_inv h0
      exact mul_ne_zero (Complex.exp_ne_zero _) hv0 hz

/-- RiemannRochTop: positive holomorphic-coordinate circles have rotation lifts avoiding finite branch sets. -/
lemma RiemannRochTop_rotGen_coordinate_circle_lifts
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ d : OpenPartialHomeomorph (OnePoint ℂ) ℂ, f x ∈ d.source ∧ d (f x) = 0 ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d (f x) ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ, ‖v‖ < r → v ≠ 0 →
        ∃ Γ : C(unitInterval, C), Γ 1 = k • Γ 0 ∧
          ∀ t, f (Γ t) ∈ d.source ∧ f (Γ t) ∉ B ∧
            f (Γ t) = d.symm
              (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * v ^ orderOf k) := by
  obtain ⟨e, d, hx, he, hfx, hd0, _, _, hdhol, hdinv, hrot, hpow⟩ :=
    RiemannRochTop_biholomorphic_power_normal_form hE hG f hf hgal x k hk
  let V := (B \ {f x})ᶜ
  have hV : IsOpen V := hB.sdiff.isClosed.isOpen_compl
  let d' := d.restrOpen V hV
  have hfx' : f x ∈ d'.source := ⟨hfx, by simp [V]⟩
  have hd0' : d' (f x) = 0 := hd0
  have hdhol' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d' (f x) := by
    simpa only [d', OpenPartialHomeomorph.coe_restrOpen] using hdhol
  have hdinv' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d'.symm 0 := by
    simpa only [d', OpenPartialHomeomorph.coe_restrOpen_symm] using hdinv
  have h0 : (0 : ℂ) ∈ e.target := he ▸ e.map_source hx
  have hei : e.symm 0 = x := by rw [← he, e.left_inv hx]
  have hc : ContinuousAt (fun z : ℂ ↦ f (e.symm z)) 0 :=
    hf.continuous.continuousAt.comp (e.continuousAt_symm h0)
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), f (e.symm z) ∈ d'.source := by
    apply hc.preimage_mem_nhds
    rw [hei]
    exact d'.open_source.mem_nhds hfx'
  have hpow' : ∀ᶠ z in 𝓝 (0 : ℂ), d' (f (e.symm z)) = z ^ orderOf k := hpow
  obtain ⟨r, hr, hcirc⟩ := RiemannRochTop_power_coordinate_circle_lift
    e d' f k (orderOf k) (orderOf_pos k) h0 hsrc hrot hpow'
  refine ⟨d', hfx', hd0', hdhol', hdinv', r, hr, ?_⟩
  intro v hv hv0
  obtain ⟨Γ, _, hend, hΓ⟩ := hcirc v hv hv0
  refine ⟨Γ, hend, ?_⟩
  intro t
  have hneq : f (Γ t) ≠ f x := by
    intro heq
    have hz : d' (f (Γ t)) = 0 := by rw [heq, hd0']
    exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hv0)
      ((hΓ t).2.2.1.symm.trans hz)
  refine ⟨(hΓ t).2.1, ?_, ?_⟩
  · intro hmem
    exact (hΓ t).2.1.2 ⟨hmem, hneq⟩
  · exact (d'.left_inv (hΓ t).2.1).symm.trans (congrArg d'.symm (hΓ t).2.2.1)

/-- RiemannRochTop: positive coordinate-circle classes have rotation monodromy for every lifted representative. -/
lemma RiemannRochTop_rotGen_coordinate_circle_classes
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ d : OpenPartialHomeomorph (OnePoint ℂ) ℂ, f x ∈ d.source ∧ d (f x) = 0 ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d (f x) ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ, ‖v‖ < r → v ≠ 0 →
        ∃ (y : ↥Bᶜ) (c : Path y y),
          (∀ t, (c t : OnePoint ℂ) ∈ d.source ∧
            (c t : OnePoint ℂ) = d.symm
              (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * v ^ orderOf k)) ∧
          ∀ (c' : Path y y), FundamentalGroup.fromPath ⟦c'⟧ = FundamentalGroup.fromPath ⟦c⟧ →
            ∀ (Γ : C(unitInterval, C)) (l : G), (∀ t, f (Γ t) = (c' t : OnePoint ℂ)) →
              Γ 1 = l • Γ 0 → ∃ q, f q = f x ∧ b4_IsRotGen E q l := by
  obtain ⟨d, hx, hd0, hdhol, hdinv, r, hr, hcirc⟩ :=
    RiemannRochTop_rotGen_coordinate_circle_lifts hE hG f hf hgal B hB x k hk
  refine ⟨d, hx, hd0, hdhol, hdinv, r, hr, ?_⟩
  intro v hv hv0
  obtain ⟨Δ, hend, hΔ⟩ := hcirc v hv hv0
  let y : ↥Bᶜ := ⟨f (Δ 0), (hΔ 0).2.1⟩
  let c : Path y y := {
    toFun := fun t ↦ ⟨f (Δ t), (hΔ t).2.1⟩
    continuous_toFun := (hf.continuous.comp Δ.continuous).subtype_mk (fun t ↦ (hΔ t).2.1)
    source' := rfl
    target' := Subtype.ext (by change f (Δ 1) = f (Δ 0); rw [hend, hgal.1]) }
  refine ⟨y, c, fun t ↦ ⟨(hΔ t).1, (hΔ t).2.2⟩, ?_⟩
  intro c' heq Γ l hΓ hΓend
  exact RiemannRochTop_rotGen_of_reference_lift hE hG f hf hgal B hfree c' c heq
    Γ Δ l k hΓ (fun _ ↦ rfl) hΓend hend x hk

/-- RiemannRochTop: small positive circles in any holomorphic chart have rotation monodromy. -/
lemma RiemannRochTop_rotGen_prescribed_chart_circles
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (x : C) (k : G) (hk : b4_IsRotGen E x k)
    (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hex : f x ∈ e.source) (he0 : e (f x) = 0)
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (f x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, ‖w‖ < r → w ≠ 0 →
      ∃ (y : ↥Bᶜ) (c : Path y y),
        (∀ t, (c t : OnePoint ℂ) = e.symm
          (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w)) ∧
        ∀ (c' : Path y y), FundamentalGroup.fromPath ⟦c'⟧ = FundamentalGroup.fromPath ⟦c⟧ →
          ∀ (Γ : C(unitInterval, C)) (l : G), (∀ t, f (Γ t) = (c' t : OnePoint ℂ)) →
            Γ 1 = l • Γ 0 → ∃ q, f q = f x ∧ b4_IsRotGen E q l := by
  obtain ⟨d, hdx, hd0, _, hd, R, hR, hcirc⟩ :=
    RiemannRochTop_rotGen_coordinate_circle_lifts hE hG f hf hgal B hB x k hk
  obtain ⟨s, hs, j, g, hjg, ⟨H⟩⟩ :=
    RiemannRochTop_sphere_charts_homotopy d e (f x) hdx hex hd0 he0 hd he B hB
  refine ⟨min s (R ^ orderOf k), lt_min hs (pow_pos hR _), ?_⟩
  intro w hw hw0
  have hws : ‖w‖ < s := lt_of_lt_of_le hw (min_le_left _ _)
  have hwR : ‖w‖ < R ^ orderOf k := lt_of_lt_of_le hw (min_le_right _ _)
  obtain ⟨v, hvpow⟩ := IsAlgClosed.exists_pow_nat_eq w (orderOf_pos k)
  have hv : ‖v‖ < R := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg v) hR.le (orderOf_pos k).ne').mp
    simpa only [← norm_pow, hvpow] using hwR
  have hv0 : v ≠ 0 := by
    intro hz
    apply hw0
    rw [← hvpow, hz, zero_pow (orderOf_pos k).ne']
  obtain ⟨Δ, hend, hΔ⟩ := hcirc v hv hv0
  obtain ⟨p, hp⟩ := RiemannRochTop_positive_circle_path s w hws hw0
  have hΔg : ∀ t, f (Δ t) = (g (p t) : OnePoint ℂ) := by
    intro t
    rw [(hjg (p t)).2, hp t, ← hvpow]
    exact (hΔ t).2.2
  let T : C(C, C) := ⟨fun z ↦ k • z, (hG k).continuous⟩
  obtain ⟨Λ, hΛ, hΛend⟩ := RiemannRochTop_coveringOn_homotopy_lift f B
    (RiemannRochTop_galois_coveringOn hE hG f hf hgal B hfree)
    T (hgal.1 k) H.symm ⟨w, hws, hw0⟩ p Δ hΔg hend
  let c := p.map j.continuous
  refine ⟨j ⟨w, hws, hw0⟩, c, ?_, ?_⟩
  · intro t
    exact ((hjg (p t)).1).trans (congrArg e.symm (hp t))
  · intro c' heq Γ l hΓ hΓend
    exact RiemannRochTop_rotGen_of_reference_lift hE hG f hf hgal B hfree c' c heq
      Γ Λ l k hΓ hΛ hΓend hΛend x hk

/-- RiemannRochTop: every positive circle in a puncture chart has rotation monodromy. -/
lemma RiemannRochTop_rotGen_fixed_chart_circle
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (x : C) (k : G) (hk : b4_IsRotGen E x k)
    (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hex : f x ∈ e.source) (he0 : e (f x) = 0)
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (f x))
    (R : ℝ) (hball : Metric.ball (0 : ℂ) R ⊆ e.target)
    (havoid : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → e.symm z ∉ B)
    (w : ℂ) (hw : ‖w‖ < R) (hw0 : w ≠ 0)
    (Γ : C(unitInterval, C)) (l : G)
    (hΓ : ∀ t, f (Γ t) = e.symm
      (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w))
    (hΓend : Γ 1 = l • Γ 0) :
    ∃ q, f q = f x ∧ b4_IsRotGen E q l := by
  obtain ⟨s, hs, hsmall⟩ := RiemannRochTop_rotGen_prescribed_chart_circles
    hE hG f hf hgal B hB hfree x k hk e hex he0 he
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let a : ℝ := min 1 (s / (2 * ‖w‖))
  have ha : 0 < a := lt_min zero_lt_one (div_pos hs (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haw : ‖(a : ℂ) * w‖ < s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hab := (le_div_iff₀ (by positivity : 0 < 2 * ‖w‖)).mp (min_le_right 1 (s / (2 * ‖w‖)))
    change a * (2 * ‖w‖) ≤ s at hab
    nlinarith
  have haw0 : (a : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hw0
  obtain ⟨y, c, hc, hrot⟩ := hsmall ((a : ℂ) * w) haw haw0
  obtain ⟨j, g, hjg, ⟨H⟩⟩ := RiemannRochTop_punctured_disk_shrink_homotopy R a ha ha1
  let W := {z : ℂ // ‖z‖ < R ∧ z ≠ 0}
  have hm : ∀ z : W, e.symm z ∈ Bᶜ := fun z ↦ havoid z z.property.1 z.property.2
  let q : C(W, ↥Bᶜ) := ⟨fun z ↦ ⟨e.symm z, hm z⟩,
    (e.continuousOn_invFun.comp_continuous continuous_subtype_val (fun z ↦ hball
      (by simpa only [Metric.mem_ball, dist_zero_right] using z.property.1))).subtype_mk hm⟩
  obtain ⟨p, hp⟩ := RiemannRochTop_positive_circle_path R w hw hw0
  have hΓj : ∀ t, f (Γ t) = (q (j (p t)) : OnePoint ℂ) := by
    intro t
    change f (Γ t) = e.symm (j (p t))
    rw [(hjg (p t)).1, hp t]
    exact hΓ t
  let T : C(C, C) := ⟨fun z ↦ l • z, (hG l).continuous⟩
  obtain ⟨Δ, hΔ, hΔend⟩ := RiemannRochTop_coveringOn_homotopy_lift f B
    (RiemannRochTop_galois_coveringOn hE hG f hf hgal B hfree)
    T (hgal.1 l) ((ContinuousMap.Homotopy.refl q).comp H) ⟨w, hw, hw0⟩ p Γ hΓj hΓend
  apply hrot c rfl Δ l _ hΔend
  intro t
  rw [hc t]
  change f (Δ t) = e.symm _
  have ht : f (Δ t) = e.symm (g (p t)) := hΔ t
  rw [(hjg (p t)).2, hp t] at ht
  rw [ht]
  congr 1
  ring

/-- RiemannRochTop: fixed puncture-chart circles detect rotation generators without a chosen reference fiber. -/
lemma RiemannRochTop_rotGen_of_chart_circle
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C] [FaithfulSMul G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (b : OnePoint ℂ) (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (heb : b ∈ e.source) (he0 : e b = 0)
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e b)
    (R : ℝ) (hball : Metric.ball (0 : ℂ) R ⊆ e.target)
    (havoid : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → e.symm z ∉ B)
    (w : ℂ) (hw : ‖w‖ < R) (hw0 : w ≠ 0)
    (Γ : C(unitInterval, C)) (l : G)
    (hΓ : ∀ t, f (Γ t) = e.symm
      (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w))
    (hΓend : Γ 1 = l • Γ 0) :
    ∃ q, f q = b ∧ b4_IsRotGen E q l := by
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf
    (b4cov_nonconst_of_galois hE f hgal (Γ 0))
  obtain ⟨x, hx⟩ := hsurj b
  obtain ⟨k, hk⟩ := b4cov_exists_rotGen hE hG x
  have hex : f x ∈ e.source := hx ▸ heb
  have hez : e (f x) = 0 := hx ▸ he0
  have heh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (f x) := hx ▸ he
  obtain ⟨q, hq, hrot⟩ := RiemannRochTop_rotGen_fixed_chart_circle
    hE hG f hf hgal B hB hfree x k hk e hex hez heh R hball havoid w hw hw0 Γ l hΓ hΓend
  exact ⟨q, hq.trans hx, hrot⟩

/-- RiemannRochTop: based positive puncture-circle classes detect rotation generators for every lift. -/
lemma RiemannRochTop_rotGen_based_circle_class
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C] [FaithfulSMul G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (b : OnePoint ℂ) (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (heb : b ∈ e.source) (he0 : e b = 0)
    (he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e b)
    (R : ℝ) (hball : Metric.ball (0 : ℂ) R ⊆ e.target)
    (havoid : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → e.symm z ∉ B)
    (w : ℂ) (hw : ‖w‖ < R) (hw0 : w ≠ 0)
    {y₀ y : ↥Bᶜ} (a : Path y₀ y) (d : Path y y)
    (hd : ∀ t, (d t : OnePoint ℂ) = e.symm
      (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w))
    (c : Path y₀ y₀)
    (hc : FundamentalGroup.fromPath ⟦c⟧ =
      FundamentalGroup.fromPath ⟦a.trans (d.trans a.symm)⟧)
    (Γ : C(unitInterval, C)) (l : G)
    (hΓ : ∀ t, f (Γ t) = (c t : OnePoint ℂ)) (hΓend : Γ 1 = l • Γ 0) :
    ∃ q, f q = b ∧ b4_IsRotGen E q l := by
  have hcover := RiemannRochTop_galois_coveringOn hE hG f hf hgal B hfree
  obtain ⟨Δ, hΔ, hΔ0, hΔ1⟩ := RiemannRochTop_coveringOn_replace_loop f B hcover
    c (a.trans (d.trans a.symm)) hc Γ hΓ
  have hend : Δ 1 = l • Δ 0 := by rw [hΔ0, hΔ1]; exact hΓend
  let T : C(C, C) := ⟨fun z ↦ l • z, (hG l).continuous⟩
  obtain ⟨Λ, hΛ, hΛend⟩ := RiemannRochTop_coveringOn_conjugated_loop_lift
    f B hcover T (hgal.1 l) a d Δ hΔ hend
  exact RiemannRochTop_rotGen_of_chart_circle hE hG f hf hgal B hB hfree
    b e heb he0 he R hball havoid w hw hw0 Λ l (fun t ↦ (hΛ t).trans (hd t)) hΛend

/-- RiemannRochTop: affine translation gives normalized holomorphic sphere charts with full target. -/
lemma RiemannRochTop_affine_centered_chart (a : ℂ) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      (a : OnePoint ℂ) ∈ e.source ∧ e a = 0 ∧ e.target = Set.univ ∧
      (∀ z : ℂ, e.symm z = ((a + z : ℂ) : OnePoint ℂ)) ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (a : OnePoint ℂ) := by
  let e := b4cov_chart0.trans (Homeomorph.addRight (-a)).toOpenPartialHomeomorph
  have hmem : (a : OnePoint ℂ) ∈ b4cov_chart0.source := by
    rw [b4cov_chart0_source]
    exact Set.mem_range_self a
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hmem, Set.mem_univ _⟩
  · change b4cov_chart0 (a : OnePoint ℂ) + -a = 0
    rw [b4cov_chart0_coe, add_neg_cancel]
  · simp [e, b4cov_chart0_target]
  · intro z
    change b4cov_chart0.symm (z - -a) = _
    rw [b4cov_chart0_symm]
    congr 1
    abel
  · have h := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (a : OnePoint ℂ)) hmem
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z ↦ b4cov_chart0 z + -a) (a : OnePoint ℂ)
    exact h.add contMDiffAt_const

/-- RiemannRochTop: based affine positive circles detect rotation generators in sphere covers. -/
lemma RiemannRochTop_rotGen_affine_circle
    {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C] [FaithfulSMul G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (a : ℂ) (R : ℝ)
    (havoid : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ((a + z : ℂ) : OnePoint ℂ) ∉ B)
    (w : ℂ) (hw : ‖w‖ < R) (hw0 : w ≠ 0)
    {y₀ y : ↥Bᶜ} (k : Path y₀ y) (d : Path y y)
    (hd : ∀ t, (d t : OnePoint ℂ) =
      ((a + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ))
    (c : Path y₀ y₀)
    (hc : FundamentalGroup.fromPath ⟦c⟧ =
      FundamentalGroup.fromPath ⟦(k.trans d).trans k.symm⟧)
    (Γ : C(unitInterval, C)) (l : G)
    (hΓ : ∀ t, f (Γ t) = (c t : OnePoint ℂ)) (hΓend : Γ 1 = l • Γ 0) :
    ∃ q, f q = (a : OnePoint ℂ) ∧ b4_IsRotGen E q l := by
  obtain ⟨e, hea, he0, heT, heinv, he⟩ := RiemannRochTop_affine_centered_chart a
  apply RiemannRochTop_rotGen_based_circle_class hE hG f hf hgal B hB hfree
    a e hea he0 he R (by rw [heT]; exact Set.subset_univ _) _ w hw hw0 k d _ c _ Γ l hΓ hΓend
  · intro z hz hz0
    rw [heinv]
    exact havoid z hz hz0
  · intro t
    rw [heinv]
    exact hd t
  · exact hc.trans (congrArg FundamentalGroup.fromPath
      (Quotient.sound (Path.Homotopic.trans_assoc k d k.symm)))

/-- RiemannRochTop: reversing a positive circular turn inverts its complex exponential. -/
lemma RiemannRochTop_positive_turn_reverse (t : unitInterval) :
    Complex.exp ((((unitInterval.symm t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))⁻¹ := by
  have he : ((((unitInterval.symm t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I + -((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    change (((1 - (t : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_neg]

/-- RiemannRochTop: reversed affine circles detect positive rotation at infinity. -/
lemma RiemannRochTop_rotGen_infinity_circle
    {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C] [FaithfulSMul G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ k : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ k • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥)
    (a : ℂ) (R : ℝ)
    (havoid : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ((a + z⁻¹ : ℂ) : OnePoint ℂ) ∉ B)
    (w : ℂ) (hw : ‖w⁻¹‖ < R) (hw0 : w ≠ 0)
    {y₀ y : ↥Bᶜ} (k : Path y₀ y) (d : Path y y)
    (hd : ∀ t, (d t : OnePoint ℂ) =
      ((a + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ))
    (c : Path y₀ y₀)
    (hc : FundamentalGroup.fromPath ⟦c⟧ =
      FundamentalGroup.fromPath ⟦(k.trans d.symm).trans k.symm⟧)
    (Γ : C(unitInterval, C)) (l : G)
    (hΓ : ∀ t, f (Γ t) = (c t : OnePoint ℂ)) (hΓend : Γ 1 = l • Γ 0) :
    ∃ q, f q = OnePoint.infty ∧ b4_IsRotGen E q l := by
  obtain ⟨e, heinfty, he0, heT, _, heinv, he⟩ := RiemannRochTop_inverse_affine_chart a
  apply RiemannRochTop_rotGen_based_circle_class hE hG f hf hgal B hB hfree
    OnePoint.infty e heinfty he0 he R (by rw [heT]; exact Set.subset_univ _)
      _ w⁻¹ hw (inv_ne_zero hw0) k d.symm _ c _ Γ l hΓ hΓend
  · intro z hz hz0
    rw [heinv z hz0]
    exact havoid z hz hz0
  · intro t
    rw [heinv _ (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hw0))]
    change (d (unitInterval.symm t) : OnePoint ℂ) = _
    rw [hd, RiemannRochTop_positive_turn_reverse, mul_inv_rev, inv_inv]
    congr 1
    ring
  · exact hc.trans (congrArg FundamentalGroup.fromPath
      (Quotient.sound (Path.Homotopic.trans_assoc k d.symm k.symm)))

/-- RiemannRochTop: inverse-coordinate disks avoid punctures bounded in the affine plane. -/
lemma RiemannRochTop_infinity_disk_avoids (B : Set (OnePoint ℂ))
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hbound : ∀ b : ℂ, (b : OnePoint ℂ) ∈ B → ‖b - a‖ < ρ) :
    ∀ z : ℂ, ‖z‖ < ρ⁻¹ → z ≠ 0 → ((a + z⁻¹ : ℂ) : OnePoint ℂ) ∉ B := by
  intro z hz hz0 hmem
  have hb := hbound (a + z⁻¹) hmem
  simp only [add_sub_cancel_left, norm_inv] at hb
  have hh : ρ < ‖z‖⁻¹ := (lt_inv_comm₀ hρ (norm_pos_iff.mpr hz0)).mpr hz
  exact (lt_irrefl ρ) (hh.trans hb)

/-- RiemannRochTop: the finite affine part of a sphere puncture set has a uniform radius bound. -/
lemma RiemannRochTop_finite_sphere_affine_bound (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (a : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ b : ℂ, (b : OnePoint ℂ) ∈ B → ‖b - a‖ < ρ := by
  let A := ((↑) : ℂ → OnePoint ℂ) ⁻¹' B
  have hA : A.Finite := hB.preimage OnePoint.coe_injective.injOn
  obtain ⟨ρ, hρ, hb⟩ := (hA.image (fun b ↦ b - a)).isBounded.exists_pos_norm_lt
  exact ⟨ρ, hρ, fun b hbB ↦ hb (b - a) ⟨b, hbB, rfl⟩⟩

/-- RiemannRochTop: circles outside a bound for affine punctures lie in the sphere complement. -/
lemma RiemannRochTop_outer_affine_circle (B : Set (OnePoint ℂ)) (a : ℂ) (ρ : ℝ)
    (hbound : ∀ b : ℂ, (b : OnePoint ℂ) ∈ B → ‖b - a‖ < ρ)
    (w : ℂ) (hw : ρ ≤ ‖w‖) :
    ∃ y : ↥Bᶜ, ∃ d : Path y y, ∀ t, (d t : OnePoint ℂ) =
      ((a + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ) := by
  let q : unitInterval → ℂ := fun t ↦ a +
    Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w
  have hq : ∀ t, (q t : OnePoint ℂ) ∉ B := by
    intro t ht
    have h := hbound (q t) ht
    have he : ‖q t - a‖ = ‖w‖ := by
      simp only [q, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [he] at h
    exact (not_lt_of_ge hw) h
  let y : ↥Bᶜ := ⟨(q 0 : OnePoint ℂ), hq 0⟩
  refine ⟨y, {
    toFun := fun t ↦ ⟨(q t : OnePoint ℂ), hq t⟩
    continuous_toFun := (OnePoint.continuous_coe.comp (by fun_prop : Continuous q)).subtype_mk hq
    source' := rfl
    target' := Subtype.ext (by simp [q, Complex.exp_two_pi_mul_I, y]) }, fun _ ↦ rfl⟩

/-- RiemannRochTop: rotation coordinates can avoid a prescribed finite set away from their center. -/
lemma RiemannRochTop_rotGen_coordinates_avoid [T1Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : b4_IsRotGen E x k) (S : Set C) (hS : S.Finite) :
    ∃ e : OpenPartialHomeomorph C E, x ∈ e.source ∧ e x = 0 ∧
      (∀ y ∈ e.source, y ≠ x → y ∉ S) ∧
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : E) ε ⊆ e.target ∧
        ∀ z ∈ Metric.ball (0 : E) ε,
          e.symm (Complex.exp (2 * Real.pi * Complex.I / (orderOf k : ℂ)) • z) =
            k • e.symm z := by
  obtain ⟨e, hx, he, _, _, ε, hε, hball, hrot⟩ :=
    RiemannRochTop_rotGen_coordinates hE hG x k hk
  let U := (S \ {x})ᶜ
  have hU : IsOpen U := hS.sdiff.isClosed.isOpen_compl
  have hxU : x ∈ U := by simp [U]
  let d := e.restrOpen U hU
  have hxd : x ∈ d.source := ⟨hx, hxU⟩
  have hd : d x = 0 := he
  have hz : (0 : E) ∈ d.target := hd ▸ d.map_source hxd
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp d.open_target 0 hz
  refine ⟨d, hxd, hd, ?_, min ε δ, lt_min hε hδ, ?_, ?_⟩
  · intro y hy hyx hyS
    exact hy.2 ⟨hyS, hyx⟩
  · exact (Metric.ball_subset_ball (min_le_right ε δ)).trans hδball
  · intro z hz
    exact hrot z (Metric.ball_subset_ball (min_le_left ε δ) hz)

/-- RiemannRochTop: rotation arcs can stay in any neighborhood of the fixed point. -/
lemma RiemannRochTop_rotGen_arc_in_open [T1Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : b4_IsRotGen E x k) (S : Set C) (hS : S.Finite)
    (U : Set C) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Γ : C(unitInterval, C), Γ 1 = k • Γ 0 ∧ ∀ t, Γ t ∈ U ∧ Γ t ∉ S := by
  obtain ⟨e, hx, he, havoid, ε, hε, hball, hrot⟩ :=
    RiemannRochTop_rotGen_coordinates_avoid hE hG x k hk S hS
  let d := e.restrOpen U hU
  have hxd : x ∈ d.source := ⟨hx, hxU⟩
  have hd : d x = 0 := he
  have hz : (0 : E) ∈ d.target := hd ▸ d.map_source hxd
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp d.open_target 0 hz
  have hsmall : 0 < min ε δ := lt_min hε hδ
  have hdball : Metric.ball (0 : E) (min ε δ) ⊆ d.target :=
    (Metric.ball_subset_ball (min_le_right ε δ)).trans hδball
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨v, hv⟩ := exists_norm_eq E (le_of_lt (half_pos hsmall))
  have hvball : v ∈ Metric.ball (0 : E) (min ε δ) := by
    simpa only [Metric.mem_ball, dist_zero_right, hv] using half_lt_self hsmall
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    linarith
  have hθ : ((2 * Real.pi / (orderOf k : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I / (orderOf k : ℂ) := by push_cast; ring
  have hdrot : ∀ z ∈ Metric.ball (0 : E) (min ε δ),
      d.symm (Complex.exp ((2 * Real.pi / (orderOf k : ℝ) : ℝ) * Complex.I) • z) =
        k • d.symm z := by
    intro z hz
    simpa only [hθ, d, OpenPartialHomeomorph.coe_restrOpen_symm] using
      hrot z (Metric.ball_subset_ball (min_le_left ε δ) hz)
  obtain ⟨Γ, _, hend, hΓ⟩ := RiemannRochTop_rotation_arc d x hd k
    (2 * Real.pi / (orderOf k : ℝ)) (min ε δ) hdball hdrot v hvball hv0
  exact ⟨Γ, hend, fun t ↦ ⟨(hΓ t).1.2, havoid (Γ t) (hΓ t).1.1 (hΓ t).2⟩⟩

/-- RiemannRochTop: a rotation generator has an arc avoiding any prescribed finite set. -/
lemma RiemannRochTop_rotGen_arc_avoid [T1Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (x : C) (k : G) (hk : b4_IsRotGen E x k) (S : Set C) (hS : S.Finite) :
    ∃ Γ : C(unitInterval, C), Γ 1 = k • Γ 0 ∧ ∀ t, Γ t ∉ S := by
  obtain ⟨Γ, hend, hΓ⟩ := RiemannRochTop_rotGen_arc_in_open hE hG x k hk S hS
    Set.univ isOpen_univ (Set.mem_univ x)
  exact ⟨Γ, hend, fun t ↦ (hΓ t).2⟩

/-- RiemannRochTop: local rotation loops stay in any prescribed neighborhood of the branch value. -/
lemma RiemannRochTop_rotGen_reference_loop_in_open [T1Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    {Y : Type} [TopologicalSpace Y] (f : C → Y) (hf : Continuous f)
    (hgal : b4_IsGaloisCover G f) (B : Set Y) (hB : B.Finite)
    (x : C) (k : G) (hk : b4_IsRotGen E x k)
    (V : Set Y) (hV : IsOpen V) (hxV : f x ∈ V) :
    ∃ (y : ↥Bᶜ) (d : Path y y) (Γ : C(unitInterval, C)),
      (∀ t, f (Γ t) = (d t : Y)) ∧ Γ 1 = k • Γ 0 ∧ ∀ t, (d t : Y) ∈ V := by
  have hfin : (f ⁻¹' B).Finite := by
    apply hB.preimage'
    intro y _
    by_cases hy : ∃ u, f u = y
    · obtain ⟨u, hu⟩ := hy
      apply (Set.finite_range (fun g : G ↦ g • u)).subset
      intro v hv
      exact hgal.2 u v (hu.trans hv.symm)
    · have hempty : f ⁻¹' {y} = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hu ↦ hy ⟨u, hu⟩
      rw [hempty]
      exact Set.finite_empty
  obtain ⟨Γ, hend, hΓ⟩ := RiemannRochTop_rotGen_arc_in_open hE hG x k hk (f ⁻¹' B) hfin
    (f ⁻¹' V) (hV.preimage hf) hxV
  let y : ↥Bᶜ := ⟨f (Γ 0), (hΓ 0).2⟩
  let d : Path y y :=
    { toFun := fun t ↦ ⟨f (Γ t), (hΓ t).2⟩
      continuous_toFun := (hf.comp Γ.continuous).subtype_mk _
      source' := rfl
      target' := Subtype.ext ((congrArg f hend).trans (hgal.1 k (Γ 0))) }
  exact ⟨y, d, Γ, fun _ ↦ rfl, hend, fun t ↦ (hΓ t).1⟩

/-- RiemannRochTop: a local rotation arc projects to a loop avoiding finitely many values. -/
lemma RiemannRochTop_rotGen_reference_loop [T1Space C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    {Y : Type} [TopologicalSpace Y] (f : C → Y) (hf : Continuous f)
    (hgal : b4_IsGaloisCover G f) (B : Set Y) (hB : B.Finite)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) :
    ∃ (y : ↥Bᶜ) (d : Path y y) (Γ : C(unitInterval, C)),
      (∀ t, f (Γ t) = (d t : Y)) ∧ Γ 1 = k • Γ 0 := by
  obtain ⟨y, d, Γ, hΓ, hend, _⟩ := RiemannRochTop_rotGen_reference_loop_in_open
    hE hG f hf hgal B hB x k hk Set.univ isOpen_univ (Set.mem_univ _)
  exact ⟨y, d, Γ, hΓ, hend⟩

/-- RiemannRochTop: adjoining a path and its translated reverse changes the initial point of a lift. -/
lemma RiemannRochTop_rotation_arc_rebase {U : Type} [TopologicalSpace U]
    {G : Type} [Group G] [MulAction G U] (k : G)
    (hk : Continuous (fun z : U ↦ k • z)) (S : Set U)
    (hS : ∀ z, z ∉ S → k • z ∉ S)
    (Γ : C(unitInterval, U)) (hend : Γ 1 = k • Γ 0) (hΓ : ∀ t, Γ t ∉ S)
    (u : U) (a : Path u (Γ 0)) (ha : ∀ t, a t ∉ S) :
    ∃ Δ : C(unitInterval, U), Δ 0 = u ∧ Δ 1 = k • u ∧ ∀ t, Δ t ∉ S := by
  let γ : Path (Γ 0) (k • Γ 0) :=
    { toContinuousMap := Γ
      source' := rfl
      target' := hend }
  let β := a.symm.map hk
  let δ := a.trans (γ.trans β)
  have hδ : Set.range δ ⊆ Sᶜ := by
    change Set.range (a.trans (γ.trans β)) ⊆ Sᶜ
    rw [Path.trans_range, Path.trans_range]
    rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ha t
    · exact hΓ t
    · exact hS _ (ha (unitInterval.symm t))
  exact ⟨δ.toContinuousMap, δ.source, δ.target, fun t ↦ hδ ⟨t, rfl⟩⟩

/-- RiemannRochTop: rotation monodromy can be realized at any point outside the branch fibers. -/
lemma RiemannRochTop_rotGen_reference_loop_at [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) (u : C) (hu : f u ∉ B) :
    ∃ (d : Path (⟨f u, hu⟩ : ↥Bᶜ) ⟨f u, hu⟩) (Δ : C(unitInterval, C)),
      (∀ t, f (Δ t) = (d t : OnePoint ℂ)) ∧ Δ 0 = u ∧ Δ 1 = k • u := by
  have hfin : (f ⁻¹' B).Finite := hB.preimage' fun y _ ↦
    b4cov_fiber_finite hE f hf (b4cov_nonconst_of_galois hE f hgal u) y
  have hopen : IsOpen (f ⁻¹' Bᶜ) := hf.continuous.isOpen_preimage _ hB.isClosed.isOpen_compl
  have hconn : IsPreconnected (f ⁻¹' Bᶜ) := by
    simpa only [Set.sdiff_eq, Set.univ_inter, Set.preimage_compl] using
      b4cov_isPreconnected_diff_finite isOpen_univ isPreconnected_univ hfin
        (fun z _ ↦ b4cov_goodPoint hE z)
  letI : ConnectedSpace (f ⁻¹' Bᶜ) :=
    isConnected_iff_connectedSpace.mp ⟨⟨u, hu⟩, hconn⟩
  letI : LocallyPathConnectedSpace C := ChartedSpace.locallyPathConnectedSpace E C
  letI : LocallyPathConnectedSpace (f ⁻¹' Bᶜ) := hopen.locallyPathConnectedSpace
  letI : PathConnectedSpace (f ⁻¹' Bᶜ) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨Γ, hend, hΓ⟩ := RiemannRochTop_rotGen_arc_avoid hE hG x k hk (f ⁻¹' B) hfin
  let a' := PathConnectedSpace.somePath (⟨u, hu⟩ : ↥(f ⁻¹' Bᶜ)) ⟨Γ 0, hΓ 0⟩
  let a : Path u (Γ 0) := a'.map continuous_subtype_val
  obtain ⟨Δ, hstart, hfinish, hΔ⟩ := RiemannRochTop_rotation_arc_rebase k (hG k).continuous
    (f ⁻¹' B) (fun z hz ↦ by simpa only [Set.mem_preimage, hgal.1 k z] using hz)
    Γ hend hΓ u a (fun t ↦ (a' t).property)
  let d : Path (⟨f u, hu⟩ : ↥Bᶜ) ⟨f u, hu⟩ :=
    { toFun := fun t ↦ ⟨f (Δ t), hΔ t⟩
      continuous_toFun := (hf.continuous.comp Δ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg f hstart)
      target' := Subtype.ext ((congrArg f hfinish).trans (hgal.1 k u)) }
  exact ⟨d, Δ, fun _ ↦ rfl, hstart, hfinish⟩

/-- RiemannRochTop: a rotation generator determines a monodromy class at any base point. -/
lemma RiemannRochTop_rotGen_monodromy_class [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {G : Type} [Group G] [Finite G] [MulAction G C]
    (hE : Module.finrank ℂ E = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hfree : ∀ z, f z ∉ B → MulAction.stabilizer G z = ⊥)
    (x : C) (k : G) (hk : b4_IsRotGen E x k) (y : ↥Bᶜ) :
    ∃ γ : FundamentalGroup ↥Bᶜ y,
      ∀ (c : Path y y), FundamentalGroup.fromPath ⟦c⟧ = γ →
        ∀ (Γ : C(unitInterval, C)) (l : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = l • Γ 0 → ∃ q, f q = f x ∧ b4_IsRotGen E q l := by
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf
    (b4cov_nonconst_of_galois hE f hgal x)
  obtain ⟨u, hu⟩ := hsurj y
  have huB : f u ∉ B := by rw [hu]; exact y.property
  obtain ⟨d, Δ, hΔ, hstart, hfinish⟩ :=
    RiemannRochTop_rotGen_reference_loop_at hE hG f hf hgal B hB x k hk u huB
  let d' : Path y y := d.cast (Subtype.ext hu.symm) (Subtype.ext hu.symm)
  refine ⟨FundamentalGroup.fromPath ⟦d'⟧, ?_⟩
  intro c hc Γ l hΓ hend
  exact RiemannRochTop_rotGen_of_reference_lift hE hG f hf hgal B hfree c d' hc
    Γ Δ l k hΓ hΔ hend (by rw [hstart, hfinish]) x hk

/-- RiemannRochTop: a finite Galois map with at most one branch value has trivial group. -/
lemma RiemannRochTop_single_branch_trivial [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {G : Type} [Group G] [Finite G] [MulAction G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : C ↦ g • x))
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hgal : b4_IsGaloisCover G f) (p : OnePoint ℂ)
    (hfree : ∀ x, f x ≠ p → MulAction.stabilizer G x = ⊥)
    (u : C) (hu : f u ≠ p) : ∀ g : G, g = 1 := by
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf
    (b4cov_nonconst_of_galois hE f hgal u)
  obtain ⟨v, hv⟩ := hsurj p
  have hfin : (f ⁻¹' {p}).Finite := by
    apply (Set.finite_range (fun g : G ↦ g • v)).subset
    intro x hx
    exact hgal.2 v x (hv.trans hx.symm)
  have hopen : IsOpen (f ⁻¹' {p}ᶜ) := hf.continuous.isOpen_preimage _
    (isClosed_singleton.isOpen_compl)
  have hconn : IsPreconnected (f ⁻¹' {p}ᶜ) := by
    simpa only [Set.sdiff_eq, Set.univ_inter, Set.preimage_compl] using
      b4cov_isPreconnected_diff_finite isOpen_univ isPreconnected_univ hfin
        (fun x _ ↦ b4cov_goodPoint hE x)
  have : ConnectedSpace (f ⁻¹' {p}ᶜ) :=
    isConnected_iff_connectedSpace.mp ⟨⟨u, hu⟩, hconn⟩
  have : LocallyPathConnectedSpace C := ChartedSpace.locallyPathConnectedSpace E C
  have : LocallyPathConnectedSpace (f ⁻¹' {p}ᶜ) := hopen.locallyPathConnectedSpace
  have : PathConnectedSpace (f ⁻¹' {p}ᶜ) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have : SimplyConnectedSpace ↥({p}ᶜ : Set (OnePoint ℂ)) :=
    RiemannRochTop_single_puncture p
  have hcov := RiemannRochTop_galois_coveringOn hE hG f hf hgal {p} hfree
  intro g
  let u' : f ⁻¹' {p}ᶜ := ⟨u, hu⟩
  let gu' : f ⁻¹' {p}ᶜ := ⟨g • u, by change f (g • u) ≠ p; rwa [hgal.1]⟩
  let Γ := PathConnectedSpace.somePath u' gu'
  let q : C(f ⁻¹' {p}ᶜ, ↥({p}ᶜ : Set (OnePoint ℂ))) :=
    ⟨({p}ᶜ : Set (OnePoint ℂ)).restrictPreimage f, hf.continuous.restrictPreimage⟩
  let c : Path (q u') (q u') := (Γ.map q.continuous).cast rfl
    (Subtype.ext (hgal.1 g u).symm)
  let Γ' : C(unitInterval, C) := ⟨fun t ↦ (Γ t).val, continuous_subtype_val.comp Γ.continuous⟩
  have hΓ : ∀ t, f (Γ' t) = (c t : OnePoint ℂ) := fun _ ↦ rfl
  have hend := RiemannRochTop_coveringOn_lift_endpoint f {p} hcov c (Path.refl (q u'))
    (Subsingleton.elim _ _) Γ' (.const _ u) hΓ (fun _ ↦ rfl)
    (congrArg Subtype.val Γ.source)
  have hgu : g • u = u := (congrArg Subtype.val Γ.target).symm.trans hend
  have hgmem : g ∈ MulAction.stabilizer G u := hgu
  simpa only [hfree u hu, Subgroup.mem_bot] using hgmem

/-- RiemannRochTop: a nonempty finite set of sphere punctures reduces to affine punctures. -/
lemma RiemannRochTop_punctured_affine {r : ℕ} (b : Fin r → OnePoint ℂ) (j : Fin r) :
    ∃ A : Set ℂ, A.Finite ∧
      Nonempty ({y : OnePoint ℂ // y ∉ Set.range b} ≃ₜ {z : ℂ // z ∉ A}) := by
  obtain ⟨e, he⟩ := RiemannRochTop_move_puncture (b j)
  let T : Set (OnePoint ℂ) := e '' Set.range b
  let A : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' T
  have hT : T.Finite := (Set.finite_range b).image e
  have hA : A.Finite := hT.preimage OnePoint.coe_injective.injOn
  have hinfty : (OnePoint.infty : OnePoint ℂ) ∈ T :=
    ⟨b j, Set.mem_range_self j, he⟩
  have hsub : Tᶜ ⊆ Set.range ((↑) : ℂ → OnePoint ℂ) := by
    rw [← OnePoint.compl_infty]
    intro x hx
    exact fun hxinf ↦ hx (by simpa only [Set.mem_singleton_iff.mp hxinf] using hinfty)
  let ep := e.subtype (p := fun y ↦ y ∉ Set.range b) (q := fun y ↦ y ∉ T)
    (fun y ↦ by simp [T])
  let ea := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange hsub
  exact ⟨A, hA, ⟨ep.trans ea.symm⟩⟩

/-- RiemannRochTop: a path avoiding finitely many punctures has a finite disk subdivision. -/
lemma RiemannRochTop_punctured_subdivision (A : Set ℂ) (hA : A.Finite)
    (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ∉ A) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ Monotone t ∧
      (∃ N, ∀ n ≥ N, t n = 1) ∧
      ∀ n, ∃ c : ℂ, ∃ ε : ℝ, 0 < ε ∧ Metric.ball c ε ⊆ Aᶜ ∧
        ∀ u ∈ Set.Icc (t n) (t (n + 1)), γ u ∈ Metric.ball c ε := by
  have hnb : ∀ u : unitInterval, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (γ u) ε ⊆ Aᶜ := by
    intro u
    exact Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds (hγ u))
  choose ε hε hball using hnb
  obtain ⟨t, ht, hmono, hlast, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun u ↦ γ ⁻¹' Metric.ball (γ u) (ε u))
      (fun _ ↦ Metric.isOpen_ball.preimage γ.continuous)
      (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (hε u)⟩)
  refine ⟨t, ht, hmono, hlast, fun n ↦ ?_⟩
  obtain ⟨u, hu⟩ := hcover n
  exact ⟨γ u, ε u, hε u, hball u, hu⟩

/-- RiemannRochTop: convex regions avoiding the punctures support relative path homotopies. -/
lemma RiemannRochTop_convex_paths_homotopic (A S : Set ℂ)
    (hS : Convex ℝ S) (havoid : S ⊆ Aᶜ) {x y : {z : ℂ // z ∉ A}}
    (γ δ : Path x y) (hγ : ∀ t, (γ t : ℂ) ∈ S)
    (hδ : ∀ t, (δ t : ℂ) ∈ S) : γ.Homotopic δ := by
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (γ p.2 : ℂ) + (p.1 : ℝ) • (δ p.2 : ℂ),
      havoid (hS (hγ p.2) (hδ p.2)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro t; apply Subtype.ext; simp
    map_one_left := by intro t; apply Subtype.ext; simp
    prop' := ?_ }⟩
  intro t u hu
  have heq : δ u = γ u := by
    rcases hu with rfl | hu
    · simp
    · have : u = 1 := Set.mem_singleton_iff.mp hu
      subst u
      simp
  apply Subtype.ext
  change (1 - (t : ℝ)) • (γ u : ℂ) + (t : ℝ) • (δ u : ℂ) = (γ u : ℂ)
  rw [heq, ← add_smul, sub_add_cancel, one_smul]

/-- RiemannRochTop: segments on a common positive ray stay beyond both endpoint radii. -/
lemma RiemannRochTop_radial_segment_norm (u : ℂ) (a t R : ℝ)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : R < ‖u‖) (hv : R < ‖a • u‖) :
    R < ‖(1 - t) • u + t • (a • u)‖ := by
  have hc : 0 ≤ 1 - t + t * a := by positivity
  rw [smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hv
  by_cases h : t = 1
  · subst t
    simpa using hv
  · have h₃ := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' h)) (sub_pos.mpr hu)
    have h₄ := mul_nonneg ht (sub_nonneg.mpr (le_of_lt hv))
    nlinarith

/-- RiemannRochTop: radial path deformations outside a bounding disk avoid all punctures. -/
lemma RiemannRochTop_radial_paths_homotopic (A : Set ℂ) (R : ℝ)
    (hA : ∀ z ∈ A, ‖z‖ ≤ R) {x y : {z : ℂ // z ∉ A}}
    (γ δ : Path x y) (hγ : ∀ t, R < ‖(γ t : ℂ)‖)
    (hδ : ∀ t, R < ‖(δ t : ℂ)‖)
    (hray : ∀ t, ∃ a : ℝ, 0 ≤ a ∧ (δ t : ℂ) = a • (γ t : ℂ)) :
    γ.Homotopic δ := by
  have hav : ∀ s t : unitInterval,
      (1 - (s : ℝ)) • (γ t : ℂ) + (s : ℝ) • (δ t : ℂ) ∉ A := by
    intro s t hm
    obtain ⟨a, ha, he⟩ := hray t
    have hn := RiemannRochTop_radial_segment_norm (γ t : ℂ) a s R ha
      s.property.1 s.property.2 (hγ t) (by simpa only [← he] using hδ t)
    rw [← he] at hn
    exact (not_le_of_gt hn) (hA _ hm)
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (γ p.2 : ℂ) + (p.1 : ℝ) • (δ p.2 : ℂ),
      hav p.1 p.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro t; apply Subtype.ext; simp
    map_one_left := by intro t; apply Subtype.ext; simp
    prop' := ?_ }⟩
  intro t u hu
  have heq : δ u = γ u := by
    rcases hu with rfl | hu
    · simp
    · have : u = 1 := Set.mem_singleton_iff.mp hu
      subst u
      simp
  apply Subtype.ext
  change (1 - (t : ℝ)) • (γ u : ℂ) + (t : ℝ) • (δ u : ℂ) = (γ u : ℂ)
  rw [heq, ← add_smul, sub_add_cancel, one_smul]

/-- RiemannRochTop: the square radius of a nonzero complex number is positive and bounded by its norm. -/
lemma RiemannRochTop_square_radius (z : ℂ) (hz : z ≠ 0) :
    0 < max |z.re| |z.im| ∧ max |z.re| |z.im| ≤ ‖z‖ := by
  refine ⟨?_, max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)⟩
  by_contra h
  have hle := le_of_not_gt h
  have hr : z.re = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have hi : z.im = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  exact hz (Complex.ext hr hi)

/-- RiemannRochTop: radial normalization lands on the square boundary outside its inscribed disk. -/
lemma RiemannRochTop_square_normalize (z : ℂ) (hz : z ≠ 0) (L : ℝ) (hL : 0 < L) :
    let w := (L / max |z.re| |z.im|) • z
    max |w.re| |w.im| = L ∧ L ≤ ‖w‖ := by
  obtain ⟨hm, hmn⟩ := RiemannRochTop_square_radius z hz
  have hc : 0 ≤ L / max |z.re| |z.im| := le_of_lt (div_pos hL hm)
  dsimp only
  have he : max |((L / max |z.re| |z.im|) • z).re|
      |((L / max |z.re| |z.im|) • z).im| = L := by
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    rw [← mul_max_of_nonneg _ _ hc, div_mul_cancel₀ _ (ne_of_gt hm)]
  refine ⟨he, ?_⟩
  exact le_trans (le_of_eq he.symm)
    (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))

/-- RiemannRochTop: exterior paths with square-boundary endpoints deform onto that boundary. -/
lemma RiemannRochTop_square_boundary_path (A : Set ℂ) (R L : ℝ) (hR : 0 ≤ R)
    (hRL : R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R)
    {x y : {z : ℂ // z ∉ A}} (γ : Path x y)
    (hγ : ∀ t, R < ‖(γ t : ℂ)‖)
    (hx : max |(x : ℂ).re| |(x : ℂ).im| = L)
    (hy : max |(y : ℂ).re| |(y : ℂ).im| = L) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      (∀ t, max |(δ t : ℂ).re| |(δ t : ℂ).im| = L) ∧
      (∀ t, (δ t : ℂ) = (L / max |(γ t : ℂ).re| |(γ t : ℂ).im|) • (γ t : ℂ)) := by
  have hL : 0 < L := lt_of_le_of_lt hR hRL
  have hn : ∀ t, (γ t : ℂ) ≠ 0 := fun t ↦ norm_pos_iff.mp (lt_of_le_of_lt hR (hγ t))
  let q : unitInterval → ℂ := fun t ↦
    (L / max |(γ t : ℂ).re| |(γ t : ℂ).im|) • (γ t : ℂ)
  have hq : ∀ t, max |(q t).re| |(q t).im| = L ∧ L ≤ ‖q t‖ :=
    fun t ↦ RiemannRochTop_square_normalize _ (hn t) L hL
  have hc : Continuous q := by
    dsimp [q]
    fun_prop (disch := intro t; exact ne_of_gt (RiemannRochTop_square_radius _ (hn t)).1)
  let δ : Path x y := {
    toFun := fun t ↦ ⟨q t, fun hm ↦ (not_le_of_gt (hRL.trans_le (hq t).2)) (hA _ hm)⟩
    continuous_toFun := hc.subtype_mk _
    source' := by apply Subtype.ext; simp [q, hx, ne_of_gt hL]
    target' := by apply Subtype.ext; simp [q, hy, ne_of_gt hL] }
  refine ⟨δ, RiemannRochTop_radial_paths_homotopic A R hA γ δ hγ
    (fun t ↦ hRL.trans_le (hq t).2) ?_, fun t ↦ (hq t).1, fun _ ↦ rfl⟩
  intro t
  exact ⟨L / max |(γ t : ℂ).re| |(γ t : ℂ).im|,
    le_of_lt (div_pos hL (RiemannRochTop_square_radius _ (hn t)).1), rfl⟩

/-- RiemannRochTop: a large positive circle has a square-boundary representative with the same basepoint. -/
lemma RiemannRochTop_outer_circle_square (A : Set ℂ) (R L : ℝ) (hR : 0 ≤ R)
    (hRL : R < L) (hA : ∀ z ∈ A, ‖z‖ ≤ R) :
    ∃ x : {z : ℂ // z ∉ A}, (x : ℂ) = (L : ℂ) ∧
      ∃ γ δ : Path x x, γ.Homotopic δ ∧
        (∀ t : unitInterval, (γ t : ℂ) =
          Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ)) ∧
        (∀ t, max |(δ t : ℂ).re| |(δ t : ℂ).im| = L) ∧
        (∀ t, (δ t : ℂ) = (L / max |(γ t : ℂ).re| |(γ t : ℂ).im|) • (γ t : ℂ)) := by
  have hL : 0 < L := lt_of_le_of_lt hR hRL
  have hnL : ‖(L : ℂ)‖ = L := by simp [abs_of_pos hL]
  let x : {z : ℂ // z ∉ A} := ⟨(L : ℂ), fun hm ↦
    (not_le_of_gt hRL) (hnL ▸ hA _ hm)⟩
  let q : unitInterval → ℂ := fun t ↦
    Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (L : ℂ)
  have hqn : ∀ t, ‖q t‖ = L := by
    intro t
    simp only [q, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hnL]
  let γ : Path x x := {
    toFun := fun t ↦ ⟨q t, fun hm ↦ (not_le_of_gt hRL) ((hqn t) ▸ hA _ hm)⟩
    continuous_toFun := by dsimp [q]; fun_prop
    source' := by apply Subtype.ext; simp [q, x]
    target' := by apply Subtype.ext; simp [q, x, Complex.exp_two_pi_mul_I] }
  have hx : max |(x : ℂ).re| |(x : ℂ).im| = L := by
    simp [x, abs_of_pos hL, le_of_lt hL]
  obtain ⟨δ, hδ, hb, he⟩ := RiemannRochTop_square_boundary_path A R L hR hRL hA γ
    (fun t ↦ by change R < ‖q t‖; rw [hqn]; exact hRL) hx hx
  exact ⟨x, rfl, γ, δ, hδ, fun _ ↦ rfl, hb, he⟩

end HodgeLean.Foundations.Program
