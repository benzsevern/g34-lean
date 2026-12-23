module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part04Part1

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

/-- RiemannRochTop: finitely many punctures have an open contractible slit complement. -/
lemma RiemannRochTop_finite_slit_domain (A : Set ℂ) (hA : A.Finite) :
    IsOpen {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} ∧
      {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} ⊆ Aᶜ ∧
      ContractibleSpace {z : ℂ // ∀ a ∈ A, z.re = a.re → z.im < a.im} := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} =
        ⋂ a ∈ A, ({z : ℂ | z.re ≠ a.re} ∪ {z : ℂ | z.im < a.im}) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, imp_iff_not_or]
    rw [heq]
    exact hA.isOpen_biInter fun a _ ↦
      (isOpen_ne_fun Complex.continuous_re continuous_const).union
        (isOpen_lt Complex.continuous_im continuous_const)
  · intro z hz hmem
    exact (lt_irrefl z.im) (hz z hmem rfl)
  · obtain ⟨h, hh⟩ := (hA.image Complex.im).bddBelow
    apply RiemannRochTop_vertical_slits_contractible A (h - 1)
    intro a ha
    have hb : h ≤ a.im := hh ⟨a, ha, rfl⟩
    linarith

/-- RiemannRochTop: a real shear separates the horizontal coordinates of finitely many points. -/
lemma RiemannRochTop_finite_separating_projection (A : Set ℂ) (hA : A.Finite) :
    ∃ t : ℝ, Set.InjOn (fun z : ℂ ↦ z.re + t * z.im) A := by
  let F : ℂ × ℂ → ℝ := fun p ↦ (p.2.re - p.1.re) / (p.1.im - p.2.im)
  obtain ⟨t, ht⟩ := ((hA.prod hA).image F).exists_notMem
  refine ⟨t, ?_⟩
  intro z hz w hw heq
  by_cases hi : z.im = w.im
  · apply Complex.ext
    · dsimp at heq
      rw [hi] at heq
      linarith
    · exact hi
  · exfalso
    apply ht
    refine ⟨(z, w), ⟨hz, hw⟩, ?_⟩
    dsimp [F]
    apply (div_eq_iff (sub_ne_zero.mpr hi)).mpr
    dsimp at heq
    nlinarith

/-- RiemannRochTop: a plane homeomorphism places finite punctures on distinct vertical lines. -/
lemma RiemannRochTop_finite_vertical_position (A : Set ℂ) (hA : A.Finite) :
    ∃ t : ℝ, ∃ e : ℂ ≃ₜ ℂ,
      (∀ z, e z = ⟨z.re + t * z.im, z.im⟩) ∧ Set.InjOn Complex.re (e '' A) := by
  obtain ⟨t, ht⟩ := RiemannRochTop_finite_separating_projection A hA
  let e : ℂ ≃ₜ ℂ := {
    toFun := fun z ↦ ⟨z.re + t * z.im, z.im⟩
    invFun := fun z ↦ ⟨z.re - t * z.im, z.im⟩
    left_inv := by intro z; apply Complex.ext <;> simp
    right_inv := by intro z; apply Complex.ext <;> simp
    continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
    continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop }
  refine ⟨t, e, fun _ ↦ rfl, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ heq
  exact congrArg e (ht hz hw heq)

/-- RiemannRochTop: a nonzero complex scaling separates the real parts of finite punctures. -/
lemma RiemannRochTop_finite_complex_scaling (A : Set ℂ) (hA : A.Finite) :
    ∃ c : ℂ, c ≠ 0 ∧ Set.InjOn Complex.re ((fun z ↦ c * z) '' A) := by
  obtain ⟨t, ht⟩ := RiemannRochTop_finite_separating_projection A hA
  let c : ℂ := ⟨1, -t⟩
  have hc : c ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [c] at this
  refine ⟨c, hc, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ heq
  apply congrArg (fun z ↦ c * z)
  apply ht hz hw
  simpa [c, Complex.mul_re] using heq

/-- RiemannRochTop: points in the finite-puncture slit domain can be joined within that domain. -/
lemma RiemannRochTop_slit_path (A : Set ℂ) (hA : A.Finite)
    (x y : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im)
    (hy : ∀ b ∈ A, (y : ℂ).re = b.re → (y : ℂ).im < b.im) :
    ∃ c : Path x y, ∀ t b, b ∈ A → (c t : ℂ).re = b.re → (c t : ℂ).im < b.im := by
  let S := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  have hs := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S := hs.2.2
  let f : C(S, {z : ℂ // z ∉ A}) := ⟨fun z ↦ ⟨z, hs.2.1 z.property⟩, by fun_prop⟩
  let c := PathConnectedSpace.somePath (⟨x, hx⟩ : S) ⟨y, hy⟩
  exact ⟨c.map f.continuous, fun t ↦ (c t).property⟩

/-- RiemannRochTop: an outer circle of prescribed radius have a stem in the slit domain. -/
lemma RiemannRochTop_plane_outer_circle_stem (A : Set ℂ) (hA : A.Finite)
    (R L : ℝ) (hL : 0 ≤ L) (hRL : R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im) :
    ∃ x : {z : ℂ // z ∉ A}, ∃ k : Path o x, ∃ d : Path x x,
      (x : ℂ) = (L : ℂ) ∧
      (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
      (∀ t, (d t : ℂ) =
        Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)) := by
  let q : unitInterval → ℂ := fun t ↦
    Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)
  have hn : ∀ t, ‖q t‖ = L := by
    intro t
    simp only [q, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
  have hq : ∀ t, q t ∉ A := by
    intro t ht
    have h := hbound (q t) ht
    rw [hn] at h
    linarith
  let x : {z : ℂ // z ∉ A} := ⟨q 0, hq 0⟩
  have hx : (x : ℂ) = (L : ℂ) := by simp [x, q]
  have hxs : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im := by
    intro b hb he
    have hr := (le_abs_self b.re).trans ((Complex.abs_re_le_norm b).trans (hbound b hb))
    have he' : L = b.re := by simpa [hx] using he
    linarith
  obtain ⟨k, hk⟩ := RiemannRochTop_slit_path A hA o x ho hxs
  refine ⟨x, k, {
    toFun := fun t ↦ ⟨q t, hq t⟩
    continuous_toFun := (by fun_prop : Continuous q).subtype_mk hq
    source' := rfl
    target' := Subtype.ext (by simp [q, x, Complex.exp_two_pi_mul_I]) }, hx, hk, fun _ ↦ rfl⟩

/-- RiemannRochTop: upper diamond cut arcs have based slit-domain stems. -/
lemma RiemannRochTop_upper_diamond_based_cut (A : Set ℂ) (hA : A.Finite)
    (R L ε : ℝ) (hRL : 2 * R < L) (hbound : ∀ z ∈ A, ‖z‖ ≤ R) (hε : 0 < ε)
    (hsep : ∀ a b : A, a ≠ b → 4 * ε ≤ |(a : ℂ).re - (b : ℂ).re|)
    (a : A) (w : ℝ) (hw : ε < w) (hR : |(a : ℂ).re| + ε ≤ R)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im) :
    ∃ p q : {z : ℂ // z ∉ A}, ∃ α : Path o p, ∃ d : Path p q, ∃ β : Path q o,
      (p : ℂ).re = (a : ℂ).re - ε ∧ (q : ℂ).re = (a : ℂ).re + ε ∧
      (∀ t b, b ∈ A → (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re - (a : ℂ).re| < w ∧ (a : ℂ).im < (d t : ℂ).im) ∧
      (∀ t b, b ∈ A → (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (∀ t, |(d t : ℂ).re| + (d t : ℂ).im = L) := by
  obtain ⟨p, q, d, hp, hq, hpS, hqS, hdg, hds⟩ :=
    RiemannRochTop_upper_diamond_cut_arc A R L ε hRL hbound hε hsep a w hw hR
  obtain ⟨α, hα⟩ := RiemannRochTop_slit_path A hA o p ho hpS
  obtain ⟨β, hβ⟩ := RiemannRochTop_slit_path A hA q o hqS ho
  exact ⟨p, q, α, d, β, hp, hq, hα, hds, hβ, hdg⟩

/-- RiemannRochTop: horizontally separated finite punctures have isolating vertical strips. -/
lemma RiemannRochTop_vertical_strip_widths (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) (a : ℂ) (ha : a ∈ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ A, |b.re - a.re| < ε → b = a := by
  let S := Complex.re '' (A \ {a})
  have hS : S.Finite := hA.sdiff.image Complex.re
  have hnot : a.re ∉ S := by
    rintro ⟨b, ⟨hb, hba⟩, heq⟩
    exact hba (hi hb ha heq)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨ε, hε, ?_⟩
  intro b hb hdist
  by_contra hba
  have hmem : b.re ∈ Metric.ball a.re ε := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hdist
  exact hball hmem ⟨b, ⟨hb, hba⟩, rfl⟩

/-- RiemannRochTop: inside an isolating disk only the central puncture affects slit membership. -/
lemma RiemannRochTop_slit_in_isolating_disk (A : Set ℂ) (a : ℂ) (ha : a ∈ A)
    (ε : ℝ) (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    (z : ℂ) (hz : ‖z - a‖ < ε) :
    (∀ b ∈ A, z.re = b.re → z.im < b.im) ↔
      (z.re = a.re → z.im < a.im) := by
  constructor
  · exact fun h ↦ h a ha
  · intro h b hb hzb
    have hw : |b.re - a.re| < ε := by
      calc
        |b.re - a.re| = |(z - a).re| := by simp [Complex.sub_re, hzb]
        _ ≤ ‖z - a‖ := Complex.abs_re_le_norm _
        _ < ε := hz
    have hba := hiso b hb hw
    subst b
    exact h hzb

/-- RiemannRochTop: the long circular arc meets the vertical centerline only below its center. -/
lemma RiemannRochTop_long_arc_cos_zero (θ : ℝ)
    (hθ : 3 * Real.pi / 4 ≤ θ ∧ θ ≤ 9 * Real.pi / 4)
    (hc : Real.cos θ = 0) : Real.sin θ = -1 := by
  have heq : θ = Real.pi + Real.pi / 2 := by
    apply le_antisymm
    · by_contra h
      have hp : 0 < Real.cos (θ - 2 * Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      rw [Real.cos_sub_two_pi, hc] at hp
      exact (lt_irrefl 0) hp
    · by_contra h
      have hn := Real.cos_neg_of_pi_div_two_lt_of_lt
        (show Real.pi / 2 < θ by linarith [Real.pi_pos]) (lt_of_not_ge h)
      rw [hc] at hn
      exact (lt_irrefl 0) hn
  rw [heq, add_comm, Real.sin_add_pi, Real.sin_pi_div_two]

/-- RiemannRochTop: small circles split into upper-strip and slit-domain arcs. -/
lemma RiemannRochTop_isolating_circle_geometry (A : Set ℂ) (a : ℂ) (ha : a ∈ A)
    (ε ρ : ℝ) (hρ : 0 < ρ) (hρε : ρ < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a) (θ : ℝ) :
    let z := a + Complex.exp ((θ : ℂ) * Complex.I) * (ρ : ℂ)
    z ∉ A ∧
    (Real.pi / 4 ≤ θ ∧ θ ≤ 3 * Real.pi / 4 →
      |z.re - a.re| < ε ∧ a.im < z.im) ∧
    (3 * Real.pi / 4 ≤ θ ∧ θ ≤ 9 * Real.pi / 4 →
      ∀ b ∈ A, z.re = b.re → z.im < b.im) := by
  dsimp only
  let z := a + Complex.exp ((θ : ℂ) * Complex.I) * (ρ : ℂ)
  have hn : ‖z - a‖ = ρ := by
    simp [z, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ]
  have hre : z.re = a.re + Real.cos θ * ρ := by
    simp [z, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have him : z.im = a.im + Real.sin θ * ρ := by
    simp [z, Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  have hw : |z.re - a.re| < ε := by
    calc
      |z.re - a.re| = |(z - a).re| := by rw [Complex.sub_re]
      _ ≤ ‖z - a‖ := Complex.abs_re_le_norm _
      _ < ε := hn ▸ hρε
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hza := hiso z hz hw
    have hzero : ‖z - a‖ = 0 := by rw [hza, sub_self, norm_zero]
    linarith
  · intro hθ
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < θ by linarith [Real.pi_pos])
      (show θ < Real.pi by linarith [Real.pi_pos])
    exact ⟨hw, by change a.im < z.im; rw [him]; nlinarith⟩
  · intro hθ
    apply (RiemannRochTop_slit_in_isolating_disk A a ha ε hiso z (hn ▸ hρε)).mpr
    intro hc
    have hcos : Real.cos θ = 0 := by rw [hre] at hc; nlinarith
    have hs := RiemannRochTop_long_arc_cos_zero θ hθ hcos
    rw [him, hs]
    linarith

/-- RiemannRochTop: positive small circles have a short strip arc and a long slit arc. -/
lemma RiemannRochTop_isolating_positive_circle (A : Set ℂ) (a : ℂ) (ha : a ∈ A)
    (ε ρ : ℝ) (hρ : 0 < ρ) (hρε : ρ < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a) :
    ∃ x : {z : ℂ // z ∉ A}, ∃ p : Path x x,
      (∀ t, (p t : ℂ) = a +
        Complex.exp (((Real.pi / 4 + (t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
          (ρ : ℂ)) ∧
      (∀ t : unitInterval, (t : ℝ) ≤ 1 / 4 →
        |(p t : ℂ).re - a.re| < ε ∧ a.im < (p t : ℂ).im) ∧
      (∀ t : unitInterval, 1 / 4 ≤ (t : ℝ) →
        ∀ b ∈ A, (p t : ℂ).re = b.re → (p t : ℂ).im < b.im) ∧
      a.re < (x : ℂ).re ∧
      ((p ⟨1 / 4, by norm_num⟩ : ℂ).re < a.re) := by
  let q : unitInterval → ℂ := fun t ↦ a +
    Complex.exp (((Real.pi / 4 + (t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (ρ : ℂ)
  have hq : ∀ t, q t ∉ A := fun t ↦
    (RiemannRochTop_isolating_circle_geometry A a ha ε ρ hρ hρε hiso _).1
  have hends : q 1 = q 0 := by
    have he : (((Real.pi / 4 + 1 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    simp only [q, Set.Icc.coe_one, Set.Icc.coe_zero, zero_mul, add_zero]
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let x : {z : ℂ // z ∉ A} := ⟨q 0, hq 0⟩
  let p : Path x x := {
    toFun := fun t ↦ ⟨q t, hq t⟩
    continuous_toFun := (by fun_prop : Continuous q).subtype_mk hq
    source' := rfl
    target' := Subtype.ext hends }
  refine ⟨x, p, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply (RiemannRochTop_isolating_circle_geometry A a ha ε ρ hρ hρε hiso _).2.1
    have := t.property.1
    constructor <;> nlinarith [Real.pi_pos]
  · intro t ht
    apply (RiemannRochTop_isolating_circle_geometry A a ha ε ρ hρ hρε hiso _).2.2
    have := t.property.2
    constructor <;> nlinarith [Real.pi_pos]
  · have hc : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    change a.re < (q 0).re
    simp only [q, Set.Icc.coe_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
    nlinarith
  · have hc : Real.cos (3 * Real.pi / 4) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    change (q ⟨1 / 4, by norm_num⟩).re < a.re
    have he : Real.pi / 4 + 1 / 4 * (2 * Real.pi) = 3 * Real.pi / 4 := by ring
    simp only [q, he, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
    nlinarith

/-- RiemannRochTop: the slit domain and strips above the punctures cover the punctured plane. -/
lemma RiemannRochTop_slit_strip_cover (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      Aᶜ = {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} ∪
        ⋃ a : A, {z : ℂ | |z.re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < z.im} := by
  have hw : ∀ a : A, ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ A, |b.re - (a : ℂ).re| < ε → b = a :=
    fun a ↦ RiemannRochTop_vertical_strip_widths A hA hi a a.property
  choose ε hε hiso using hw
  refine ⟨ε, hε, ?_⟩
  ext z
  constructor
  · intro hz
    by_cases hc : ∀ a ∈ A, z.re = a.re → z.im < a.im
    · exact Or.inl hc
    · right
      push_neg at hc
      obtain ⟨a, ha, hre, hle⟩ := hc
      have him : a.im < z.im := by
        by_contra hn
        have heq : z = a := Complex.ext hre (le_antisymm (le_of_not_gt hn) hle)
        exact hz (heq.symm ▸ ha)
      apply Set.mem_iUnion.mpr
      refine ⟨⟨a, ha⟩, ?_⟩
      exact ⟨by simpa only [hre, sub_self, abs_zero] using hε ⟨a, ha⟩, him⟩
  · rintro (hc | hc)
    · intro hz
      exact (lt_irrefl z.im) (hc z hz rfl)
    · obtain ⟨a, hwidth, him⟩ := Set.mem_iUnion.mp hc
      intro hz
      have heq := hiso a z hz hwidth
      exact (lt_irrefl (a : ℂ).im) (by simpa only [heq] using him)

/-- RiemannRochTop: upper vertical strips are open convex regions of the plane. -/
lemma RiemannRochTop_upper_strip_open_convex (a : ℂ) (ε : ℝ) :
    IsOpen {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im} ∧
      Convex ℝ {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im} := by
  have heq : {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im} =
      Complex.re ⁻¹' Set.Ioo (a.re - ε) (a.re + ε) ∩ Complex.im ⁻¹' Set.Ioi a.im := by
    ext z
    simp only [Set.mem_setOf_eq, abs_lt, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioo, Set.mem_Ioi]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, h₃⟩
  rw [heq]
  refine ⟨(isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioi.preimage Complex.continuous_im), ?_⟩
  exact ((convex_Ioo (a.re - ε) (a.re + ε)).linear_preimage Complex.reLm).inter
    ((convex_Ioi a.im).linear_preimage Complex.imLm)

/-- RiemannRochTop: a cut strip meets the slit domain precisely away from its central ray. -/
lemma RiemannRochTop_slit_strip_overlap (A : Set ℂ) (a : ℂ) (ha : a ∈ A) (ε : ℝ)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a) :
    {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im} ∩
      {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im} =
    {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im} ∩ {z : ℂ | z.re ≠ a.re} := by
  ext z
  constructor
  · rintro ⟨hzU, hzV⟩
    refine ⟨hzV, ?_⟩
    intro heq
    exact (not_lt_of_gt hzV.2) (hzU a ha heq)
  · rintro ⟨hzV, hzne⟩
    refine ⟨?_, hzV⟩
    intro b hb hzb
    have hbwidth : |b.re - a.re| < ε := by rw [← hzb]; exact hzV.1
    have hba := hiso b hb hbwidth
    exact False.elim (hzne (hzb.trans (congrArg Complex.re hba)))

/-- RiemannRochTop: finite punctures with distinct horizontal coordinates have disjoint cut strips. -/
lemma RiemannRochTop_disjoint_vertical_strips (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      (∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) ∧
      Pairwise (fun a b : A ↦ Disjoint
        {z : ℂ | |z.re - (a : ℂ).re| < ε a}
        {z : ℂ | |z.re - (b : ℂ).re| < ε b}) := by
  have hw : ∀ a : A, ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ A, |b.re - (a : ℂ).re| < δ → b = a :=
    fun a ↦ RiemannRochTop_vertical_strip_widths A hA hi a a.property
  choose δ hδ hiso using hw
  refine ⟨fun a ↦ δ a / 3, fun a ↦ div_pos (hδ a) (by norm_num), ?_, ?_⟩
  · intro a b hb hw
    exact hiso a b hb (by linarith [hδ a])
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro z hza hzb
    have hda : δ a ≤ |(b : ℂ).re - (a : ℂ).re| := by
      apply le_of_not_gt
      intro h
      exact hab (Subtype.ext (hiso a b b.property h)).symm
    have hdb : δ b ≤ |(b : ℂ).re - (a : ℂ).re| := by
      rw [abs_sub_comm]
      apply le_of_not_gt
      intro h
      exact hab (Subtype.ext (hiso b a a.property h))
    have hz : |(b : ℂ).re - z.re| < δ b / 3 := by
      simpa only [Set.mem_setOf_eq, abs_sub_comm] using hzb
    have ht := abs_sub_le (b : ℂ).re z.re (a : ℂ).re
    change |z.re - (a : ℂ).re| < δ a / 3 at hza
    linarith [abs_nonneg ((b : ℂ).re - (a : ℂ).re)]

/-- RiemannRochTop: any isolating strip widths give the slit-domain covering. -/
lemma RiemannRochTop_slit_strip_cover_of_widths (A : Set ℂ) (ε : A → ℝ)
    (hε : ∀ a, 0 < ε a)
    (hiso : ∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) :
    Aᶜ = {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} ∪
      ⋃ a : A, {z : ℂ | |z.re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < z.im} := by
  ext z
  constructor
  · intro hz
    by_cases hc : ∀ a ∈ A, z.re = a.re → z.im < a.im
    · exact Or.inl hc
    · right
      push_neg at hc
      obtain ⟨a, ha, hre, hle⟩ := hc
      have him : a.im < z.im := by
        by_contra hn
        have heq : z = a := Complex.ext hre (le_antisymm (le_of_not_gt hn) hle)
        exact hz (heq.symm ▸ ha)
      apply Set.mem_iUnion.mpr
      refine ⟨⟨a, ha⟩, ?_⟩
      exact ⟨by simpa only [hre, sub_self, abs_zero] using hε ⟨a, ha⟩, him⟩
  · rintro (hc | hc)
    · intro hz
      exact (lt_irrefl z.im) (hc z hz rfl)
    · obtain ⟨a, hwidth, him⟩ := Set.mem_iUnion.mp hc
      intro hz
      have heq := hiso a z hz hwidth
      exact (lt_irrefl (a : ℂ).im) (by simpa only [heq] using him)

/-- RiemannRochTop: the punctured plane has a slit cover with pairwise disjoint upper strips. -/
lemma RiemannRochTop_disjoint_slit_strip_cover (A : Set ℂ) (hA : A.Finite)
    (hi : Set.InjOn Complex.re A) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      (∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) ∧
      Pairwise (fun a b : A ↦ Disjoint
        {z : ℂ | |z.re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < z.im}
        {z : ℂ | |z.re - (b : ℂ).re| < ε b ∧ (b : ℂ).im < z.im}) ∧
      Aᶜ = {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} ∪
        ⋃ a : A, {z : ℂ | |z.re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < z.im} := by
  obtain ⟨ε, hε, hiso, hdisj⟩ := RiemannRochTop_disjoint_vertical_strips A hA hi
  refine ⟨ε, hε, hiso, ?_, RiemannRochTop_slit_strip_cover_of_widths A ε hε hiso⟩
  intro a b hab
  exact (hdisj hab).mono (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.1)

/-- RiemannRochTop: a path in a slit-strip overlap stays on one side of the cut. -/
lemma RiemannRochTop_slit_overlap_path_side (A : Set ℂ) (a : ℂ) (ha : a ∈ A) (ε : ℝ)
    (γ : C(unitInterval, ℂ))
    (hγ : ∀ t, (∀ b ∈ A, (γ t).re = b.re → (γ t).im < b.im) ∧
      |(γ t).re - a.re| < ε ∧ a.im < (γ t).im) :
    (∀ t, (γ t).re < a.re) ∨ (∀ t, a.re < (γ t).re) := by
  have hne : ∀ t, (γ t).re ≠ a.re := by
    intro t heq
    exact (not_lt_of_gt (hγ t).2.2) ((hγ t).1 a ha heq)
  have h := isPreconnected_univ.mapsTo_Ioi_or_Iio
    (Complex.continuous_re.comp γ.continuous).continuousOn (fun t _ ↦ hne t)
  rcases h with h | h
  · exact Or.inr (fun t ↦ h (Set.mem_univ t))
  · exact Or.inl (fun t ↦ h (Set.mem_univ t))

/-- RiemannRochTop: the two sides of an upper cut strip are disjoint contractible regions. -/
lemma RiemannRochTop_upper_strip_halves (a : ℂ) (ε : ℝ) (hε : 0 < ε) :
    let V := {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im}
    ContractibleSpace ↥(V ∩ {z : ℂ | z.re < a.re}) ∧
      ContractibleSpace ↥(V ∩ {z : ℂ | a.re < z.re}) ∧
      Disjoint (V ∩ {z : ℂ | z.re < a.re}) (V ∩ {z : ℂ | a.re < z.re}) := by
  dsimp only
  have hV := (RiemannRochTop_upper_strip_open_convex a ε).2
  refine ⟨?_, ?_, ?_⟩
  · apply (hV.inter ((convex_Iio a.re).linear_preimage Complex.reLm)).contractibleSpace
    refine ⟨⟨a.re - ε / 2, a.im + 1⟩, ⟨?_, ?_⟩, ?_⟩
    · change |a.re - ε / 2 - a.re| < ε
      rw [abs_lt]
      constructor <;> linarith
    · change a.im < a.im + 1
      linarith
    · change a.re - ε / 2 < a.re
      linarith
  · apply (hV.inter ((convex_Ioi a.re).linear_preimage Complex.reLm)).contractibleSpace
    refine ⟨⟨a.re + ε / 2, a.im + 1⟩, ⟨?_, ?_⟩, ?_⟩
    · change |a.re + ε / 2 - a.re| < ε
      rw [abs_lt]
      constructor <;> linarith
    · change a.im < a.im + 1
      linarith
    · change a.re < a.re + ε / 2
      linarith
  · apply Set.disjoint_left.mpr
    intro z hzL hzR
    have hL : z.re < a.re := hzL.2
    have hR : a.re < z.re := hzR.2
    exact (not_lt_of_gt hR) hL

/-- RiemannRochTop: a two-valued cut transition is continuous away from its central line. -/
lemma RiemannRochTop_cut_transition_continuousAt
    {Y : Type} [TopologicalSpace Y] (u v : Y) (a : ℝ) (z : ℂ) (hz : z.re ≠ a) :
    ContinuousAt (fun w : ℂ ↦ if w.re < a then u else v) z := by
  by_cases hlt : z.re < a
  · apply (show ContinuousAt (fun _ : ℂ ↦ u) z from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hlt] with w hw
    simp only [if_pos hw]
  · have hgt : a < z.re := lt_of_le_of_ne (le_of_not_gt hlt) hz.symm
    apply (show ContinuousAt (fun _ : ℂ ↦ v) z from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hgt] with w hw
    simp only [if_neg (not_lt_of_gt hw)]

/-- RiemannRochTop: relative group-valued gauges define a bundle over an open cover. -/
def RiemannRochTop_gauge_bundle_core
    {ι X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (g : ι → X → G)
    (hg : ∀ i j, ContinuousOn
      (fun p : X × G ↦ (g j p.1)⁻¹ * g i p.1 * p.2) ((U i ∩ U j) ×ˢ Set.univ)) :
    FiberBundleCore ι X G where
  baseSet := U
  isOpen_baseSet := hU
  indexAt x := Classical.choose (hcover x)
  mem_baseSet_at x := Classical.choose_spec (hcover x)
  coordChange i j x v := (g j x)⁻¹ * g i x * v
  coordChange_self := by intro i x hx v; simp
  continuousOn_coordChange := hg
  coordChange_comp := by intro i j k x hx v; simp [mul_assoc]

/-- RiemannRochTop: a bundle core with discrete fiber has a covering projection. -/
lemma RiemannRochTop_discrete_bundle_covering
    {ι X F : Type} [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F]
    (Z : FiberBundleCore ι X F) : IsCoveringMap Z.proj := by
  exact IsCoveringMap.mk Z.proj (fun _ : X ↦ F)
    (fun x ↦ Z.localTriv (Z.indexAt x)) (fun x ↦ Z.mem_baseSet_at x)

/-- RiemannRochTop: disjoint peripheral charts reduce gauge continuity to overlaps with one common chart. -/
lemma RiemannRochTop_star_cover_gauge_continuity
    {ι X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Option ι → Set X)
    (hdisj : Pairwise (fun i j : ι ↦ Disjoint (U (some i)) (U (some j))))
    (g : ι → X → G) (hg : ∀ i, ContinuousOn (g i) (U none ∩ U (some i))) :
    let χ : Option ι → X → G := fun i ↦ i.elim (fun _ ↦ 1) g
    ∀ i j, ContinuousOn (fun p : X × G ↦ (χ j p.1)⁻¹ * χ i p.1 * p.2)
      ((U i ∩ U j) ×ˢ Set.univ) := by
  dsimp only
  intro i j
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [Option.elim_none, inv_one, one_mul]
    exact continuousOn_snd
  · have hc : ContinuousOn (fun p : X × G ↦ g j p.1)
        ((U none ∩ U (some j)) ×ˢ Set.univ) :=
      (hg j).comp continuousOn_fst (fun _ hp ↦ hp.1)
    simp only [Option.elim_none, Option.elim_some, mul_one]
    change ContinuousOn ((fun p : X × G ↦ g j p.1)⁻¹ * Prod.snd) _
    exact hc.inv.mul continuousOn_snd
  · have hc : ContinuousOn (fun p : X × G ↦ g i p.1)
        ((U (some i) ∩ U none) ×ˢ Set.univ) :=
      (hg i).comp continuousOn_fst (fun _ hp ↦ ⟨hp.1.2, hp.1.1⟩)
    simp only [Option.elim_none, Option.elim_some, inv_one, one_mul]
    change ContinuousOn ((fun p : X × G ↦ g i p.1) * Prod.snd) _
    exact hc.mul continuousOn_snd
  · by_cases hij : i = j
    · subst j
      simp only [Option.elim_some, inv_mul_cancel, one_mul]
      exact continuousOn_snd
    · rw [Set.disjoint_iff_inter_eq_empty.mp (hdisj hij), Set.empty_prod]
      exact continuousOn_empty _

/-- RiemannRochTop: arbitrary discrete group labels give coverings with specified cut transitions. -/
lemma RiemannRochTop_cut_label_covering
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      (∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (k : A → G),
      ∃ Z : FiberBundleCore (Option A) {z : ℂ // z ∉ A} G,
        Z.baseSet none = {z : {z : ℂ // z ∉ A} |
          ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im} ∧
        (∀ a : A, Z.baseSet (some a) =
          {z : {z : ℂ // z ∉ A} |
            |(z : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (z : ℂ).im}) ∧
        (∀ (a : A) (z : {z : ℂ // z ∉ A}) (v : G), Z.coordChange none (some a) z v =
          (if (z : ℂ).re < (a : ℂ).re then 1 else k a)⁻¹ * v) ∧
        (∀ i j x v k, Z.coordChange i j x (v * k) = Z.coordChange i j x v * k) ∧
        IsCoveringMap Z.proj := by
  obtain ⟨ε, hε, hiso, hdisj, hcovset⟩ := RiemannRochTop_disjoint_slit_strip_cover A hA hi
  refine ⟨ε, hε, hiso, ?_⟩
  intro G _ _ _ k
  let B := {z : ℂ // z ∉ A}
  let U : Option A → Set B := fun i ↦ match i with
    | none => {z : B | ∀ b ∈ A, (z : ℂ).re = b.re → (z : ℂ).im < b.im}
    | some a => {z : B | |(z : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (z : ℂ).im}
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | a)
    · exact (RiemannRochTop_finite_slit_domain A hA).1.preimage continuous_subtype_val
    · exact (RiemannRochTop_upper_strip_open_convex a (ε a)).1.preimage continuous_subtype_val
  have hcover : ∀ z : B, ∃ i, z ∈ U i := by
    intro z
    have hz : (z : ℂ) ∈ {z : ℂ | ∀ a ∈ A, z.re = a.re → z.im < a.im} ∪
        ⋃ a : A, {z : ℂ | |z.re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < z.im} := by
      rw [← hcovset]
      exact z.property
    rcases hz with hz | hz
    · exact ⟨none, hz⟩
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
      exact ⟨some a, ha⟩
  have hd : Pairwise (fun a b : A ↦ Disjoint (U (some a)) (U (some b))) := by
    intro a b hab
    exact (hdisj hab).preimage Subtype.val
  let g : A → B → G := fun a z ↦ if (z : ℂ).re < (a : ℂ).re then 1 else k a
  have hg : ∀ a, ContinuousOn (g a) (U none ∩ U (some a)) := by
    intro a z hz
    have hne : (z : ℂ).re ≠ (a : ℂ).re := by
      intro heq
      exact (not_lt_of_gt hz.2.2) (hz.1 a a.property heq)
    change ContinuousWithinAt
      ((fun w : ℂ ↦ if w.re < (a : ℂ).re then (1 : G) else k a) ∘ Subtype.val) _ z
    exact ((RiemannRochTop_cut_transition_continuousAt (1 : G) (k a) (a : ℂ).re z hne).comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  let χ : Option A → B → G := fun i ↦ i.elim (fun _ ↦ 1) g
  let Z := RiemannRochTop_gauge_bundle_core U hU hcover χ
    (RiemannRochTop_star_cover_gauge_continuity U hd g hg)
  refine ⟨Z, rfl, fun _ ↦ rfl, ?_, ?_, RiemannRochTop_discrete_bundle_covering Z⟩
  · intro a z v
    change (if (z : ℂ).re < (a : ℂ).re then (1 : G) else k a)⁻¹ * 1 * v = _
    rw [mul_one]
  · intro i j x v k
    exact (mul_assoc ((χ j x)⁻¹ * χ i x) v k).symm

/-- RiemannRochTop: transport within one bundle chart keeps its fiber coordinate fixed. -/
lemma RiemannRochTop_monodromy_in_chart
    {X U F : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace F]
    (f : U → X) (hf : IsCoveringMap f) (e : Bundle.Trivialization F f)
    {x y : X} (c : Path x y) (hc : ∀ t, c t ∈ e.baseSet) (u : f ⁻¹' {x}) :
    (hf.monodromy ⟦c⟧ u : U) = e.toOpenPartialHomeomorph.symm (y, (e u).2) := by
  let Δ : C(unitInterval, U) :=
    ⟨fun t ↦ e.toOpenPartialHomeomorph.symm (c t, (e u).2),
      e.continuousOn_invFun.comp_continuous
        (c.continuous.prodMk continuous_const) (fun t ↦ e.mem_target.mpr (hc t))⟩
  have hΔ : f ∘ Δ = c := funext fun t ↦ e.proj_symm_apply' (hc t)
  have hu : (u : U) ∈ e.source := e.mem_source.mpr (by
    rw [u.property]
    simpa using hc 0)
  have hΔ0 : Δ 0 = u := by
    change e.toOpenPartialHomeomorph.symm (c 0, (e u).2) = u
    have hfu : f u = x := u.property
    simpa only [c.source, hfu] using e.symm_apply_mk_proj hu
  have h := hf.monodromy_eq_apply_one hΔ hΔ0
  change (hf.monodromy ⟦c⟧ u : U) =
    e.toOpenPartialHomeomorph.symm (c 1, (e u).2) at h
  simpa only [c.target] using h

/-- RiemannRochTop: chart transport followed by a chart change is the core transition map. -/
lemma RiemannRochTop_bundle_monodromy_coordinates
    {ι X F : Type} [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F]
    (Z : FiberBundleCore ι X F) (i j : ι) {x y : X}
    (c : Path x y) (hc : ∀ t, c t ∈ Z.baseSet i) (hj : y ∈ Z.baseSet j)
    (u : Z.proj ⁻¹' {x}) :
    ((Z.localTriv j) ((RiemannRochTop_discrete_bundle_covering Z).monodromy ⟦c⟧ u)).2 =
      Z.coordChange i j y ((Z.localTriv i) u).2 := by
  rw [RiemannRochTop_monodromy_in_chart Z.proj
    (RiemannRochTop_discrete_bundle_covering Z) (Z.localTriv i) c hc u]
  rw [Z.localTriv_symm_apply, Z.localTriv_apply]
  exact Z.coordChange_comp i (Z.indexAt y) j y
    ⟨⟨by simpa using hc 1, Z.mem_baseSet_at y⟩, hj⟩ _

/-- RiemannRochTop: a loop through two charts acts by its two transition maps. -/
lemma RiemannRochTop_bundle_two_chart_loop
    {ι X F : Type} [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F]
    (Z : FiberBundleCore ι X F) (i j : ι) {x p q : X}
    (a : Path x p) (d : Path p q) (b : Path q x)
    (ha : ∀ t, a t ∈ Z.baseSet i) (hd : ∀ t, d t ∈ Z.baseSet j)
    (hb : ∀ t, b t ∈ Z.baseSet i) (u : Z.proj ⁻¹' {x}) :
    ((Z.localTriv i) ((RiemannRochTop_discrete_bundle_covering Z).monodromy
      ⟦(a.trans d).trans b⟧ u)).2 =
      Z.coordChange j i q (Z.coordChange i j p ((Z.localTriv i) u).2) := by
  let hf := RiemannRochTop_discrete_bundle_covering Z
  have hx : x ∈ Z.baseSet i := by simpa using ha 0
  have hp : p ∈ Z.baseSet j := by simpa using hd 0
  have hq : q ∈ Z.baseSet i := by simpa using hb 0
  change ((Z.localTriv i) (hf.monodromy
    (((Path.Homotopic.Quotient.mk a).trans (.mk d)).trans (.mk b)) u)).2 = _
  rw [hf.monodromy_trans_apply, hf.monodromy_trans_apply]
  trans Z.coordChange i i x
    ((Z.localTriv i) (hf.monodromy ⟦d⟧ (hf.monodromy ⟦a⟧ u))).2
  · exact RiemannRochTop_bundle_monodromy_coordinates Z i i b hb hx _
  rw [Z.coordChange_self i x hx]
  exact (RiemannRochTop_bundle_monodromy_coordinates Z j i d hd hq _).trans
    (congrArg (Z.coordChange j i q)
      (RiemannRochTop_bundle_monodromy_coordinates Z i j a ha hp u))

/-- RiemannRochTop: identity and inverse-label transitions give left multiplication by the label. -/
lemma RiemannRochTop_bundle_two_chart_label
    {ι X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (Z : FiberBundleCore ι X G) (i j : ι) {x p q : X}
    (a : Path x p) (d : Path p q) (b : Path q x)
    (ha : ∀ t, a t ∈ Z.baseSet i) (hd : ∀ t, d t ∈ Z.baseSet j)
    (hb : ∀ t, b t ∈ Z.baseSet i) (k : G)
    (hp : ∀ v, Z.coordChange i j p v = v)
    (hq : ∀ v, Z.coordChange i j q v = k⁻¹ * v) (u : Z.proj ⁻¹' {x}) :
    ((Z.localTriv i) ((RiemannRochTop_discrete_bundle_covering Z).monodromy
      ⟦(a.trans d).trans b⟧ u)).2 = k * ((Z.localTriv i) u).2 := by
  have hqi : q ∈ Z.baseSet i := by simpa using hb 0
  have hqj : q ∈ Z.baseSet j := by simpa using hd 1
  have hrev (v : G) : Z.coordChange j i q v = k * v := by
    have h := Z.coordChange_comp j i j q ⟨⟨hqj, hqi⟩, hqj⟩ v
    rw [hq, Z.coordChange_self j q hqj] at h
    calc
      Z.coordChange j i q v = k * (k⁻¹ * Z.coordChange j i q v) := by simp
      _ = k * v := congrArg (k * ·) h
  exact (RiemannRochTop_bundle_two_chart_loop Z i j a d b ha hd hb u).trans
    (by rw [hp, hrev])

/-- RiemannRochTop: equivariant transition maps make fiberwise right translations continuous. -/
lemma RiemannRochTop_bundle_right_translation_continuous
    {ι X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Z : FiberBundleCore ι X G)
    (hZ : ∀ i j x v k, Z.coordChange i j x (v * k) = Z.coordChange i j x v * k)
    (k : G) : Continuous (fun p : Z.TotalSpace ↦
      (⟨p.1, (show G from p.2) * k⟩ : Z.TotalSpace)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let i := Z.indexAt p.1
  have hp : p ∈ (Z.localTriv i).source := Z.mem_baseSet_at p.1
  have hn := (Z.localTriv i).open_source.mem_nhds hp
  apply ((Z.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (f := fun z : Z.TotalSpace ↦ (⟨z.1, (show G from z.2) * k⟩ : Z.TotalSpace)) hn).mpr
  have he : ContinuousAt (Z.localTriv i) p :=
    (Z.localTriv i).continuousOn.continuousAt hn
  convert he.fst.prodMk (he.snd.mul continuousAt_const) using 1
  ext z
  · rfl
  · exact hZ _ _ _ _ k

/-- RiemannRochTop: transport in an equivariant group bundle commutes with right multiplication. -/
lemma RiemannRochTop_bundle_monodromy_right_mul
    {ι X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (Z : FiberBundleCore ι X G)
    (hZ : ∀ i j x v k, Z.coordChange i j x (v * k) = Z.coordChange i j x v * k)
    {x y : X} (c : Path.Homotopic.Quotient x y) (u : Z.proj ⁻¹' {x}) (k : G) :
    (show G from ((RiemannRochTop_discrete_bundle_covering Z).monodromy c
      ⟨⟨u.val.1, (show G from u.val.2) * k⟩, u.property⟩).val.2) =
      (show G from ((RiemannRochTop_discrete_bundle_covering Z).monodromy c u).val.2) * k := by
  induction c using Quotient.inductionOn with
  | h c =>
    let T : C(Z.TotalSpace, Z.TotalSpace) :=
      ⟨fun p ↦ ⟨p.1, (show G from p.2) * k⟩,
        RiemannRochTop_bundle_right_translation_continuous Z hZ k⟩
    have h := RiemannRochTop_monodromy_naturality Z.proj
      (RiemannRochTop_discrete_bundle_covering Z) T (fun _ ↦ rfl) c u
    exact congrArg (fun p : Z.TotalSpace ↦ (show G from p.2)) h

/-- RiemannRochTop: right-equivariant permutation representations come from left translations. -/
lemma RiemannRochTop_right_equivariant_perm_hom
    {P G : Type} [Group P] [Group G] (ψ : P →* Equiv.Perm G)
    (hψ : ∀ p v k, ψ p (v * k) = ψ p v * k) :
    ∃ φ : P →* G, ∀ p v, ψ p v = φ p * v := by
  let φ : P →* G :=
    { toFun := fun p ↦ ψ p 1
      map_one' := by simp
      map_mul' := by
        intro p q
        rw [map_mul]
        change ψ p (ψ q 1) = ψ p 1 * ψ q 1
        simpa using hψ p 1 (ψ q 1) }
  refine ⟨φ, ?_⟩
  intro p v
  change ψ p v = ψ p 1 * v
  simpa using hψ p 1 v

/-- RiemannRochTop: a discrete equivariant bundle gives group-valued monodromy in any base chart. -/
lemma RiemannRochTop_bundle_chart_monodromy_hom
    {ι X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (Z : FiberBundleCore ι X G)
    (hZ : ∀ i j x v k, Z.coordChange i j x (v * k) = Z.coordChange i j x v * k)
    (i : ι) (x : X) (hx : x ∈ Z.baseSet i) :
    ∃ φ : FundamentalGroup X x →* G,
      ∀ (c : FundamentalGroup X x) (u : Z.proj ⁻¹' {x}),
        ((Z.localTriv i) ((RiemannRochTop_discrete_bundle_covering Z).monodromy c.asHom u)).2 =
          φ c * ((Z.localTriv i) u).2 := by
  let hf := RiemannRochTop_discrete_bundle_covering Z
  let e : (Z.proj ⁻¹' {x}) ≃ G :=
    ((Z.localTriv i).preimageSingletonHomeomorph hx).toEquiv
  let ψ := e.permCongrHom.toMonoidHom.comp (hf.monodromyPerm x)
  have he (u : Z.proj ⁻¹' {x}) (k : G) :
      e ⟨⟨u.val.1, (show G from u.val.2) * k⟩, u.property⟩ = e u * k := by
    exact hZ _ _ _ _ k
  have ht (c : Path.Homotopic.Quotient x x) (u : Z.proj ⁻¹' {x}) (k : G) :
      e (hf.monodromy c ⟨⟨u.val.1, (show G from u.val.2) * k⟩, u.property⟩) =
        e (hf.monodromy c u) * k := by
    induction c using Quotient.inductionOn with
    | h c =>
      let T : C(Z.TotalSpace, Z.TotalSpace) :=
        ⟨fun p ↦ ⟨p.1, (show G from p.2) * k⟩,
          RiemannRochTop_bundle_right_translation_continuous Z hZ k⟩
      have h := RiemannRochTop_monodromy_naturality Z.proj hf T (fun _ ↦ rfl) c u
      exact (congrArg (fun p : Z.TotalSpace ↦ ((Z.localTriv i) p).2) h).trans
        (hZ _ _ _ _ k)
  have hψ : ∀ c v k, ψ c (v * k) = ψ c v * k := by
    intro c v k
    change e (hf.monodromy c.asHom (e.symm (v * k))) =
      e (hf.monodromy c.asHom (e.symm v)) * k
    have hi : e.symm (v * k) =
        ⟨⟨(e.symm v).val.1, (show G from (e.symm v).val.2) * k⟩, (e.symm v).property⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    rw [hi]
    exact ht c.asHom (e.symm v) k
  obtain ⟨φ, hφ⟩ := RiemannRochTop_right_equivariant_perm_hom ψ hψ
  refine ⟨φ, ?_⟩
  intro c u
  have h := hφ c (e u)
  change e (hf.monodromy c.asHom (e.symm (e u))) = φ c * e u at h
  change e (hf.monodromy c.asHom u) = φ c * e u
  simpa only [e.symm_apply_apply] using h

/-- RiemannRochTop: cut-crossing loops have arbitrary prescribed images under group homomorphisms. -/
lemma RiemannRochTop_cut_label_monodromy
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      (∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (k : A → G),
      ∃ φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G,
      ∀ (a : A) (p q : {z : ℂ // z ∉ A}) (α : Path x p) (δ : Path p q) (β : Path q x),
        (∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) →
        (∀ t, |(δ t : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (δ t : ℂ).im) →
        (∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) →
        (p : ℂ).re < (a : ℂ).re → (a : ℂ).re < (q : ℂ).re →
        φ (FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧) = k a := by
  obtain ⟨ε, hε, hiso, hcov⟩ := RiemannRochTop_cut_label_covering A hA hi
  refine ⟨ε, hε, hiso, ?_⟩
  intro G _ _ _ k
  obtain ⟨Z, hU, hV, hchange, hZ, _⟩ := hcov G k
  have hxZ : x ∈ Z.baseSet none := by rw [hU]; exact hx
  obtain ⟨φ, hφ⟩ := RiemannRochTop_bundle_chart_monodromy_hom Z hZ none x hxZ
  refine ⟨φ, ?_⟩
  intro a p q α δ β hα hδ hβ hp hq
  have hαZ : ∀ t, α t ∈ Z.baseSet none := by intro t; rw [hU]; exact hα t
  have hδZ : ∀ t, δ t ∈ Z.baseSet (some a) := by intro t; rw [hV]; exact hδ t
  have hβZ : ∀ t, β t ∈ Z.baseSet none := by intro t; rw [hU]; exact hβ t
  have hleft : ∀ v, Z.coordChange none (some a) p v = v := by
    intro v
    rw [hchange, if_pos hp, inv_one, one_mul]
  have hright : ∀ v, Z.coordChange none (some a) q v = (k a)⁻¹ * v := by
    intro v
    rw [hchange, if_neg (not_lt_of_gt hq)]
  let u := ((Z.localTriv none).preimageSingletonHomeomorph hxZ).symm (1 : G)
  have hlabel := RiemannRochTop_bundle_two_chart_label Z none (some a)
    α δ β hαZ hδZ hβZ (k a) hleft hright u
  have hvalue := hφ (FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧) u
  exact mul_right_cancel (hvalue.symm.trans hlabel)

/-- RiemannRochTop: each isolating upper strip meets the slit domain on both sides of its cut. -/
lemma RiemannRochTop_cut_crossing_points (A : Set ℂ) (a : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a) :
    ∃ p q : ℂ,
      (∀ b ∈ A, p.re = b.re → p.im < b.im) ∧
      (∀ b ∈ A, q.re = b.re → q.im < b.im) ∧
      (|p.re - a.re| < ε ∧ a.im < p.im) ∧
      (|q.re - a.re| < ε ∧ a.im < q.im) ∧ p.re < a.re ∧ a.re < q.re := by
  let p : ℂ := ⟨a.re - ε / 2, a.im + 1⟩
  let q : ℂ := ⟨a.re + ε / 2, a.im + 1⟩
  have hp : p.re < a.re := by dsimp [p]; linarith
  have hq : a.re < q.re := by dsimp [q]; linarith
  have hpw : |p.re - a.re| < ε := by
    rw [abs_of_neg (sub_neg.mpr hp)]
    dsimp [p]
    linarith
  have hqw : |q.re - a.re| < ε := by
    rw [abs_of_pos (sub_pos.mpr hq)]
    dsimp [q]
    linarith
  refine ⟨p, q, ?_, ?_, ⟨hpw, ?_⟩, ⟨hqw, ?_⟩, hp, hq⟩
  · intro b hb heq
    have hba := hiso b hb (by rw [← heq]; exact hpw)
    exact (hp.ne (heq.trans (congrArg Complex.re hba))).elim
  · intro b hb heq
    have hba := hiso b hb (by rw [← heq]; exact hqw)
    exact (hq.ne' (heq.trans (congrArg Complex.re hba))).elim
  · dsimp [p]; linarith
  · dsimp [q]; linarith

/-- RiemannRochTop: slit-domain stems and upper-strip paths give based cut-crossing loops. -/
lemma RiemannRochTop_cut_crossing_paths (A : Set ℂ) (hA : A.Finite)
    (a : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hiso : ∀ b ∈ A, |b.re - a.re| < ε → b = a)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im) :
    ∃ (p q : {z : ℂ // z ∉ A}) (α : Path x p) (δ : Path p q) (β : Path q x),
      (∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
      (∀ t, |(δ t : ℂ).re - a.re| < ε ∧ a.im < (δ t : ℂ).im) ∧
      (∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
      (p : ℂ).re < a.re ∧ a.re < (q : ℂ).re := by
  obtain ⟨p, q, hpS, hqS, hpV, hqV, hp, hq⟩ :=
    RiemannRochTop_cut_crossing_points A a ε hε hiso
  let B := {z : ℂ // z ∉ A}
  let S := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  let V := {z : ℂ | |z.re - a.re| < ε ∧ a.im < z.im}
  obtain ⟨_, hSA, hS⟩ := RiemannRochTop_finite_slit_domain A hA
  letI : ContractibleSpace S := hS
  letI : ContractibleSpace V :=
    (RiemannRochTop_upper_strip_open_convex a ε).2.contractibleSpace ⟨p, hpV⟩
  have hVA : V ⊆ Aᶜ := by
    intro z hz hza
    have heq := hiso z hza hz.1
    exact (ne_of_lt hz.2) (congrArg Complex.im heq).symm
  let fS : C(S, B) := ⟨fun z ↦ ⟨z, hSA z.property⟩, by fun_prop⟩
  let fV : C(V, B) := ⟨fun z ↦ ⟨z, hVA z.property⟩, by fun_prop⟩
  let α := PathConnectedSpace.somePath (⟨x, hx⟩ : S) ⟨p, hpS⟩
  let δ := PathConnectedSpace.somePath (⟨p, hpV⟩ : V) ⟨q, hqV⟩
  let β := PathConnectedSpace.somePath (⟨q, hqS⟩ : S) ⟨x, hx⟩
  exact ⟨⟨p, hSA hpS⟩, ⟨q, hSA hqS⟩,
    α.map fS.continuous, δ.map fV.continuous, β.map fS.continuous,
    fun t ↦ (α t).property, fun t ↦ (δ t).property, fun t ↦ (β t).property, hp, hq⟩

/-- RiemannRochTop: one geometric family of cut loops have arbitrary group-valued images. -/
lemma RiemannRochTop_cut_loops_prescribed_images
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im) :
    ∃ ε : A → ℝ, (∀ a, 0 < ε a) ∧
      (∀ (a : A) (b : ℂ), b ∈ A → |b.re - (a : ℂ).re| < ε a → b = a) ∧
      ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
        (∀ a : A, ∃ (p q : {z : ℂ // z ∉ A})
          (α : Path x p) (δ : Path p q) (β : Path q x),
          (∀ t, ∀ b ∈ A, (α t : ℂ).re = b.re → (α t : ℂ).im < b.im) ∧
          (∀ t, |(δ t : ℂ).re - (a : ℂ).re| < ε a ∧ (a : ℂ).im < (δ t : ℂ).im) ∧
          (∀ t, ∀ b ∈ A, (β t : ℂ).re = b.re → (β t : ℂ).im < b.im) ∧
          (p : ℂ).re < (a : ℂ).re ∧ (a : ℂ).re < (q : ℂ).re ∧
          FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧ = γ a) ∧
        ∀ (G : Type) [Group G] (k : A → G),
          ∃ φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = k a := by
  obtain ⟨ε, hε, hiso, hm⟩ := RiemannRochTop_cut_label_monodromy A hA hi x hx
  have hpaths (a : A) :=
    RiemannRochTop_cut_crossing_paths A hA a (ε a) (hε a) (hiso a) x hx
  choose p q α δ β hα hδ hβ hp hq using hpaths
  let γ : A → FundamentalGroup {z : ℂ // z ∉ A} x :=
    fun a ↦ FundamentalGroup.fromPath ⟦((α a).trans (δ a)).trans (β a)⟧
  refine ⟨ε, hε, hiso, γ, ?_, ?_⟩
  · intro a
    exact ⟨p a, q a, α a, δ a, β a, hα a, hδ a, hβ a, hp a, hq a, rfl⟩
  · intro G _ k
    letI : TopologicalSpace G := ⊥
    letI : DiscreteTopology G := ⟨rfl⟩
    obtain ⟨φ, hφ⟩ := hm G k
    exact ⟨φ, fun a ↦ hφ a (p a) (q a) (α a) (δ a) (β a)
      (hα a) (hδ a) (hβ a) (hp a) (hq a)⟩

/-- RiemannRochTop: paths lying in a simply connected subset are homotopic in the ambient space. -/
lemma RiemannRochTop_paths_homotopic_in_subset
    {X : Type} [TopologicalSpace X] (S : Set X) [SimplyConnectedSpace S]
    {x y : X} (α β : Path x y) (hα : ∀ t, α t ∈ S) (hβ : ∀ t, β t ∈ S) :
    α.Homotopic β := by
  have hx : x ∈ S := by simpa using hα 0
  have hy : y ∈ S := by simpa using hα 1
  let α' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨α t, hα t⟩
      continuous_toFun := α.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact α.source
      target' := by apply Subtype.ext; exact α.target }
  let β' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨β t, hβ t⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact β.source
      target' := by apply Subtype.ext; exact β.target }
  exact (SimplyConnectedSpace.paths_homotopic α' β').map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))

/-- RiemannRochTop: based segments contained with their stems in a simply connected set have trivial class. -/
lemma RiemannRochTop_based_segment_in_subset_eq_one
    {X : Type} [TopologicalSpace X] (S : Set X) [SimplyConnectedSpace S]
    {x p q : X} (α : Path x p) (d : Path p q) (β : Path q x)
    (hα : ∀ t, α t ∈ S) (hd : ∀ t, d t ∈ S) (hβ : ∀ t, β t ∈ S) :
    FundamentalGroup.fromPath ⟦α.trans (d.trans β)⟧ = 1 := by
  have hx : x ∈ S := by simpa using hα 0
  have hr : Set.range (α.trans (d.trans β)) ⊆ S := by
    rw [Path.trans_range, Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.mpr hα)
      (Set.union_subset (Set.range_subset_iff.mpr hd) (Set.range_subset_iff.mpr hβ))
  have hh := RiemannRochTop_paths_homotopic_in_subset S (α.trans (d.trans β)) (Path.refl x)
    (fun t ↦ hr ⟨t, rfl⟩) (fun _ ↦ hx)
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hh)

/-- RiemannRochTop: a connecting segment in a simply connected stem domain does not change a based cut class. -/
lemma RiemannRochTop_based_segment_prefix_class
    {X : Type} [TopologicalSpace X] (S : Set X) [SimplyConnectedSpace S]
    {o x p q : X} (a : Path o x) (g : Path x p) (a₀ : Path o p)
    (d : Path p q) (b : Path q o)
    (ha : ∀ t, a t ∈ S) (hg : ∀ t, g t ∈ S) (ha₀ : ∀ t, a₀ t ∈ S) :
    FundamentalGroup.fromPath ⟦a.trans ((g.trans d).trans b)⟧ =
      FundamentalGroup.fromPath ⟦(a₀.trans d).trans b⟧ := by
  have hr : Set.range (a.trans g) ⊆ S := by
    rw [Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.mpr ha) (Set.range_subset_iff.mpr hg)
  have hh := RiemannRochTop_paths_homotopic_in_subset S (a.trans g) a₀
    (fun t ↦ hr ⟨t, rfl⟩) ha₀
  apply congrArg FundamentalGroup.fromPath
  apply Quotient.sound
  exact ((Path.Homotopic.refl a).hcomp (Path.Homotopic.trans_assoc g d b)).trans
    ((Path.Homotopic.trans_assoc a g (d.trans b)).symm.trans
      ((hh.hcomp (Path.Homotopic.refl (d.trans b))).trans
        (Path.Homotopic.trans_assoc a₀ d b).symm))

/-- RiemannRochTop: an open cover gives a finite subdivision whose subpaths lie in single charts. -/
lemma RiemannRochTop_open_cover_subpaths
    {ι X : Type} [TopologicalSpace X] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {x y : X} (c : Path x y) :
    ∃ N : ℕ, ∃ t : Fin (N + 1) → unitInterval,
      t 0 = 0 ∧ t (Fin.last N) = 1 ∧
      ∀ k : Fin N, ∃ i, ∀ u, c.subpath (t k.castSucc) (t k.succ) u ∈ U i := by
  obtain ⟨t, ht, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ c ⁻¹' U i) (fun i ↦ (hU i).preimage c.continuous)
      (fun u _ ↦ by obtain ⟨i, hi⟩ := hcover (c u); exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨N, fun k ↦ t k.val, ht, hN N le_rfl, ?_⟩
  intro k
  obtain ⟨i, hi⟩ := hsub k.val
  refine ⟨i, ?_⟩
  intro u
  change c.subpath (t k.val) (t (k.val + 1)) u ∈ U i
  have hmem : c.subpath (t k.val) (t (k.val + 1)) u ∈
      c '' Set.Icc (t k.val) (t (k.val + 1)) := by
    rw [← Set.uIcc_of_le (hmono (Nat.le_succ _)), ← Path.range_subpath]
    exact Set.mem_range_self u
  obtain ⟨v, hv, heq⟩ := hmem
  rw [← heq]
  exact hi hv

/-- RiemannRochTop: compatible path squares identify three-segment based loops. -/
lemma RiemannRochTop_based_path_squares
    {X : Type} [TopologicalSpace X] {x p q p' q' : X}
    (a : Path x p) (d : Path p q) (b : Path q x)
    (a' : Path x p') (d' : Path p' q') (b' : Path q' x)
    (L : Path p p') (R : Path q q')
    (ha : (a.trans L).Homotopic a')
    (hd : (d.trans R).Homotopic (L.trans d'))
    (hb : (R.trans b').Homotopic b) :
    ((a.trans d).trans b).Homotopic ((a'.trans d').trans b') := by
  apply ((Path.Homotopic.refl (a.trans d)).hcomp hb.symm).trans
  apply (Path.Homotopic.trans_assoc (a.trans d) R b').symm.trans
  apply Path.Homotopic.hcomp ?_ (Path.Homotopic.refl b')
  apply (Path.Homotopic.trans_assoc a d R).trans
  apply ((Path.Homotopic.refl a).hcomp hd).trans
  apply (Path.Homotopic.trans_assoc a L d').symm.trans
  exact ha.hcomp (Path.Homotopic.refl d')

/-- RiemannRochTop: connected overlap choices identify loops through simply connected charts. -/
lemma RiemannRochTop_two_chart_loops_homotopic
    {X : Type} [TopologicalSpace X] (S T : Set X)
    [SimplyConnectedSpace S] [SimplyConnectedSpace T] {x p q p' q' : X}
    (a : Path x p) (d : Path p q) (b : Path q x)
    (a' : Path x p') (d' : Path p' q') (b' : Path q' x)
    (L : Path p p') (R : Path q q')
    (ha : ∀ t, a t ∈ S) (hd : ∀ t, d t ∈ T) (hb : ∀ t, b t ∈ S)
    (ha' : ∀ t, a' t ∈ S) (hd' : ∀ t, d' t ∈ T) (hb' : ∀ t, b' t ∈ S)
    (hL : ∀ t, L t ∈ S ∩ T) (hR : ∀ t, R t ∈ S ∩ T) :
    ((a.trans d).trans b).Homotopic ((a'.trans d').trans b') := by
  have htrans {u v w : X} (α : Path u v) (β : Path v w) (W : Set X)
      (hα : ∀ t, α t ∈ W) (hβ : ∀ t, β t ∈ W) : ∀ t, α.trans β t ∈ W := by
    apply Set.range_subset_iff.mp
    rw [Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.mpr hα) (Set.range_subset_iff.mpr hβ)
  apply RiemannRochTop_based_path_squares a d b a' d' b' L R
  · exact RiemannRochTop_paths_homotopic_in_subset S _ _
      (htrans a L S ha (fun t ↦ (hL t).1)) ha'
  · exact RiemannRochTop_paths_homotopic_in_subset T _ _
      (htrans d R T hd (fun t ↦ (hR t).2))
      (htrans L d' T (fun t ↦ (hL t).2) hd')
  · exact RiemannRochTop_paths_homotopic_in_subset S _ _
      (htrans R b' S (fun t ↦ (hR t).1) hb') hb


end HodgeLean.Foundations.Program
