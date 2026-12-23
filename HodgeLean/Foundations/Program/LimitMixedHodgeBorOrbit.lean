module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSchwarzPick
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

/-!
# The nilpotent orbit theorem for maps `ℍ → ℍ`

Track E1, stage LIM1. Let `f : ℍ → ℍ` be holomorphic with `f(z + m) = f(z) + c` for real `m > 0` and
`c`. Then `f(z) - (c/m) z` converges as `Im z → ∞`, with error `O(e^{-2π Im z / m})`
(`e1bor_orbit_scalar`). This is the one-dimensional nilpotent orbit theorem: `c/m` plays the role of
the monodromy logarithm.

The proof uses the Schwarz--Pick lemma (`LimitMixedHodgeBorSchwarzPick`) twice:
* `|f(z) - f(w)|² Im z Im w ≤ |z - w|² Im f(z) Im f(w)` bounds `|f'(z)| ≤ 2 Im f(z) / Im z`;
* `Im f(x + iy) ≤ y · Im f(x + i)` for `y ≥ 1`, and `Im f` is periodic in `x`, so
  `Im f(z) = O(Im z)` and `f'` is bounded as `Im z → ∞`.
Then `f'` is periodic, holomorphic and bounded, so it converges to some `ℓ'` exponentially fast
(Mathlib's `Function.Periodic.exp_decay_sub_of_bounded_at_inf`, Riemann's removable singularity
theorem in the variable `q = e^{2πiz/m}`). The mean value inequality on a horizontal segment of
length `m` gives `ℓ' = c/m`, and on vertical rays it bounds `g = f - (c/m) z`, which is periodic;
so `g` converges exponentially fast as well.
-/

noncomputable section

open Complex Set Filter Topology Asymptotics
open scoped UpperHalfPlane Manifold Real

namespace HodgeLean.Foundations.Program

/-- Extension by zero of a function on `ℍ` to `ℂ`, so that Mathlib's results on periodic
functions `ℂ → ℂ` near `i∞` apply.
Source: Mathlib `Function.Periodic.cuspFunction` (`Mathlib/Analysis/Complex/Periodic.lean`);
Serre, *A Course in Arithmetic*, ch. VII, §2 (functions on `ℍ` and their `q`-expansions). -/
def e1bor_ext (f : ℍ → ℂ) : ℂ → ℂ := fun w ↦ if h : 0 < w.im then f ⟨w, h⟩ else 0

example (f : ℍ → ℂ) (z : ℍ) : e1bor_ext f z = f z := by simp [e1bor_ext, z.im_pos]

theorem e1bor_ext_coe (f : ℍ → ℂ) (z : ℍ) : e1bor_ext f z = f z := by
  simp [e1bor_ext, z.im_pos]

theorem e1bor_ext_coe' {f : ℍ → ℂ} {w : ℂ} (hw : 0 < w.im) : e1bor_ext f w = f ⟨w, hw⟩ := by
  simp [e1bor_ext, hw]

theorem e1bor_ext_of_im_nonpos (f : ℍ → ℂ) {w : ℂ} (hw : w.im ≤ 0) : e1bor_ext f w = 0 := by
  simp [e1bor_ext, not_lt.mpr hw]

theorem e1bor_ext_eventuallyEq (f : ℍ → ℂ) {w : ℂ} (hw : 0 < w.im) :
    e1bor_ext f =ᶠ[𝓝 w] f ∘ UpperHalfPlane.ofComplex := by
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
  simp only [e1bor_ext, Function.comp_apply, show 0 < u.im from hu, ↓reduceDIte,
    UpperHalfPlane.ofComplex_apply_of_im_pos hu]

theorem e1bor_ext_differentiableAt {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {w : ℂ}
    (hw : 0 < w.im) : DifferentiableAt ℂ (e1bor_ext f) w := by
  have := (UpperHalfPlane.mdifferentiable_iff.mp hf w hw).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
  exact this.congr_of_eventuallyEq (e1bor_ext_eventuallyEq f hw)

theorem e1bor_ext_differentiableOn {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    DifferentiableOn ℂ (e1bor_ext f) {w : ℂ | 0 < w.im} := fun _ hw ↦
  (e1bor_ext_differentiableAt hf hw).differentiableWithinAt

/-- An exponential `O`-bound along `Im → ∞`, made explicit. -/
theorem e1bor_bound_of_isBigO {φ : ℂ → ℂ} {m : ℝ}
    (h : φ =O[comap Complex.im atTop] fun w ↦ Real.exp (-2 * π * w.im / m)) :
    ∃ C > 0, ∃ R : ℝ, ∀ w : ℂ, R ≤ w.im → ‖φ w‖ ≤ C * Real.exp (-2 * π * w.im / m) := by
  obtain ⟨C, hC, hw⟩ := h.exists_pos
  rw [isBigOWith_iff] at hw
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hw)
  refine ⟨C, hC, R, fun w hw ↦ ?_⟩
  have := hR w.im hw w rfl
  rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this

theorem e1bor_eventually_im_ge (R : ℝ) : ∀ᶠ w in comap Complex.im atTop, R ≤ w.im :=
  tendsto_comap.eventually (eventually_ge_atTop R)

section Orbit

variable {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)))
include hf

/-- Schwarz--Pick, squared chordal form: `|f z - f w|² Im z Im w ≤ |z - w|² Im f z Im f w`. -/
theorem e1bor_normSq_sub_le (z w : ℍ) :
    ‖(f z : ℂ) - f w‖ ^ 2 * (z.im * w.im) ≤ ‖(z : ℂ) - w‖ ^ 2 * ((f z).im * (f w).im) := by
  have h := e1bor_dist_le_of_mdifferentiable hf z w
  have hc : Real.cosh (dist (f z) (f w)) ≤ Real.cosh (dist z w) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact h)
  rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.dist_eq]
    at hc
  have h1 : 0 < (f z).im * (f w).im := mul_pos (f z).im_pos (f w).im_pos
  have h2 : 0 < z.im * w.im := mul_pos z.im_pos w.im_pos
  have h3 : ‖(f z : ℂ) - f w‖ ^ 2 / (2 * (f z).im * (f w).im) ≤
      ‖(z : ℂ) - w‖ ^ 2 / (2 * z.im * w.im) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
  nlinarith

/-- The derivative bound `|f'(z)| ≤ 2 Im f(z) / Im z`. -/
theorem e1bor_norm_deriv_le (z : ℍ) :
    ‖deriv (e1bor_ext fun z ↦ (f z : ℂ)) z‖ ≤ 2 * (f z).im / z.im := by
  have hd := (e1bor_ext_differentiableAt hf z.im_pos).hasDerivAt
  refine hd.le_of_lip' (by have := (f z).im_pos; have := z.im_pos; positivity) ?_
  have hcont : ContinuousAt (fun w ↦ (e1bor_ext (fun z ↦ (f z : ℂ)) w).im) z :=
    Complex.continuous_im.continuousAt.comp (e1bor_ext_differentiableAt hf z.im_pos).continuousAt
  have hFz' : e1bor_ext (fun z ↦ (f z : ℂ)) z = f z := e1bor_ext_coe _ z
  have e1 : ∀ᶠ w in 𝓝 (z : ℂ), (e1bor_ext (fun z ↦ (f z : ℂ)) w).im < 2 * (f z).im :=
    hcont.eventually (gt_mem_nhds (by
      change (e1bor_ext (fun z ↦ (f z : ℂ)) z).im < _
      rw [hFz', UpperHalfPlane.coe_im]; linarith [(f z).im_pos]))
  have e2 : ∀ᶠ w in 𝓝 (z : ℂ), z.im / 2 < w.im :=
    Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (by rw [UpperHalfPlane.coe_im]; linarith [z.im_pos]))
  filter_upwards [e1, e2] with w hw1 hw2
  have hwpos : 0 < w.im := by linarith [z.im_pos]
  set w' : ℍ := ⟨w, hwpos⟩
  have hFw : e1bor_ext (fun z ↦ (f z : ℂ)) w = f w' := e1bor_ext_coe _ w'
  rw [hFw] at hw1
  rw [hFw, hFz']
  have key := e1bor_normSq_sub_le hf w' z
  have hfw : (f w').im < 2 * (f z).im := hw1
  have hz := z.im_pos
  have hfz := (f z).im_pos
  have hfw0 := (f w').im_pos
  have hb : ‖(f w' : ℂ) - f z‖ ^ 2 ≤ (2 * (f z).im / z.im * ‖w - (z : ℂ)‖) ^ 2 := by
    have h1 : ‖(f w' : ℂ) - f z‖ ^ 2 * (w'.im * z.im) ≤
        ‖w - (z : ℂ)‖ ^ 2 * (2 * (f z).im * (f z).im) := by
      refine key.trans ?_
      have : (w' : ℂ) = w := rfl
      rw [this]
      gcongr
    have h2 : (z.im * z.im) / 2 ≤ w'.im * z.im := by
      change (z.im * z.im) / 2 ≤ w.im * z.im
      nlinarith
    rw [mul_pow, div_pow, mul_pow]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖(f w' : ℂ) - f z‖, sq_nonneg ‖w - (z : ℂ)‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hb

omit hf in
theorem e1bor_per_int {m c : ℝ} (hper : ∀ z : ℍ, (f (m +ᵥ z) : ℂ) = f z + c) (k : ℤ) (z : ℍ) :
    (f ((k * m) +ᵥ z) : ℂ) = f z + k * c := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    simp only [Int.cast_natCast] at ih
    rw [show ((k + 1 : ℤ) : ℝ) * m = m + k * m by push_cast; ring, ← vadd_vadd, hper, ih]
    push_cast; ring
  | pred k ih =>
    have := hper ((((-(k : ℤ) - 1 : ℤ) : ℝ) * m) +ᵥ z)
    rw [vadd_vadd, show m + (((-(k : ℤ) - 1 : ℤ) : ℝ) * m) = ((-(k : ℤ) : ℤ) : ℝ) * m by
      push_cast; ring, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- `Im f(x + iy) ≤ y · Im f(x + i)` for `y ≥ 1`. -/
theorem e1bor_im_le_vertical (x y : ℝ) (hy : 1 ≤ y) :
    (f ⟨x + y * I, by simp; linarith⟩).im ≤ y * (f ⟨x + I, by simp⟩).im := by
  have h := e1bor_im_le_exp_dist_mul_im hf ⟨x + I, by simp⟩ ⟨x + y * I, by simp; linarith⟩
  have hd : dist (⟨x + I, by simp⟩ : ℍ) ⟨x + y * I, by simp; linarith⟩ = Real.log y := by
    rw [UpperHalfPlane.dist_of_re_eq (by simp [UpperHalfPlane.re]), Real.dist_eq]
    simp only [UpperHalfPlane.im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero, mul_one, zero_add,
      Real.log_one, zero_sub, abs_neg, add_zero]
    exact abs_of_nonneg (Real.log_nonneg hy)
  rwa [hd, Real.exp_log (by linarith)] at h

/-- `Im f` grows at most linearly: `Im f(z) ≤ M Im z` for `Im z ≥ 1`. -/
theorem e1bor_im_le_linear {m c : ℝ} (hm : 0 < m)
    (hper : ∀ z : ℍ, (f (m +ᵥ z) : ℂ) = f z + c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, 1 ≤ z.im → (f z).im ≤ M * z.im := by
  have hcont : Continuous fun x : ℝ ↦ (f ⟨x + I, by simp⟩).im := by
    have hfc : Continuous fun z ↦ (f z : ℂ) := hf.continuous
    have : Continuous fun x : ℝ ↦ (⟨x + I, by simp⟩ : ℍ) :=
      UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by fun_prop)
    exact Complex.continuous_im.comp (hfc.comp this)
  have hperx : Function.Periodic (fun x : ℝ ↦ (f ⟨x + I, by simp⟩).im) m := by
    intro x
    have := hper ⟨x + I, by simp⟩
    have h2 : (m +ᵥ (⟨x + I, by simp⟩ : ℍ)) = ⟨(x + m : ℝ) + I, by simp⟩ := by
      apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
    rw [h2] at this
    simp only
    rw [show (f ⟨(x + m : ℝ) + I, _⟩).im = ((f ⟨(x + m : ℝ) + I, by simp⟩ : ℂ)).im from rfl, this]
    simp
  obtain ⟨M, hM⟩ := (hperx.isBounded_of_continuous hm.ne' hcont).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have h1 := e1bor_im_le_vertical hf z.re z.im hz
  have hz' : (⟨z.re + z.im * I, by simp; linarith⟩ : ℍ) = z := by
    apply UpperHalfPlane.ext; simp [Complex.ext_iff]
  rw [hz'] at h1
  have h2 : (f ⟨z.re + I, by simp⟩).im ≤ max M 0 :=
    (hM ⟨z.re, rfl⟩).trans (le_max_left _ _)
  calc (f z).im ≤ z.im * (f ⟨z.re + I, by simp⟩).im := h1
    _ ≤ z.im * max M 0 := by gcongr
    _ = max M 0 * z.im := mul_comm _ _

variable {m c : ℝ} (hm : 0 < m) (hper : ∀ z : ℍ, (f (m +ᵥ z) : ℂ) = f z + c)
include hm hper

omit hf hm in
theorem e1bor_ext_add (w : ℂ) (hw : 0 < w.im) :
    e1bor_ext (fun z ↦ (f z : ℂ)) (w + m) = e1bor_ext (fun z ↦ (f z : ℂ)) w + c := by
  have hw' : 0 < (w + m).im := by simpa using hw
  have : (⟨w + m, hw'⟩ : ℍ) = m +ᵥ (⟨w, hw⟩ : ℍ) := by
    apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd, add_comm]
  simp only [e1bor_ext, hw, hw', ↓reduceDIte, this, hper]

omit hf hm in
/-- The derivative of `f` (extended by zero) is `m`-periodic. -/
theorem e1bor_deriv_periodic :
    Function.Periodic (e1bor_ext fun z : ℍ ↦ deriv (e1bor_ext fun z ↦ (f z : ℂ)) z) m := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + m).im := by simpa using hw
    rw [e1bor_ext_coe' hw', e1bor_ext_coe' hw]
    have hev : (fun u ↦ e1bor_ext (fun z ↦ (f z : ℂ)) (u + m)) =ᶠ[𝓝 w]
        (fun u ↦ e1bor_ext (fun z ↦ (f z : ℂ)) u + c) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
      exact e1bor_ext_add hper u hu
    rw [← deriv_comp_add_const, hev.deriv_eq, deriv_add_const]
  · have hw' : ¬ 0 < (w + m).im := by simpa using hw
    simp [e1bor_ext, hw]

/-- **The one-dimensional nilpotent orbit theorem.** If `f : ℍ → ℍ` is holomorphic with
`f(z + m) = f(z) + c`, then `f(z) - (c/m) z` converges as `Im z → ∞`, with error
`O(e^{-2π Im z / m})`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.9 and (4.12) (the nilpotent orbit theorem,
here for the period map of a family of elliptic curves); Borel, J. Differential Geom. 6 (1972),
§3; Ahlfors, *Conformal Invariants*, §1-2 (Schwarz--Pick). -/
theorem e1bor_orbit_scalar :
    ∃ (ℓ : ℂ) (C R : ℝ), ∀ z : ℍ, R ≤ z.im →
      ‖(f z : ℂ) - (c / m) * z - ℓ‖ ≤ C * Real.exp (-2 * π * z.im / m) := by
  set F := e1bor_ext fun z ↦ (f z : ℂ) with hF
  set D := e1bor_ext fun z : ℍ ↦ deriv F z with hD
  have hU := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hFdiff := e1bor_ext_differentiableOn hf
  have hDdiff : DifferentiableOn ℂ (deriv F) {w : ℂ | 0 < w.im} := hFdiff.deriv hU
  have hDeq : ∀ w : ℂ, 0 < w.im → D =ᶠ[𝓝 w] deriv F := fun w hw ↦ by
    filter_upwards [hU.mem_nhds hw] with u hu
    exact e1bor_ext_coe' (f := fun z : ℍ ↦ deriv F z) hu
  -- `D` is periodic, holomorphic and bounded near `i∞`
  have hDper : Function.Periodic D m := e1bor_deriv_periodic hper
  have hDhol : ∀ᶠ w in comap Complex.im atTop, DifferentiableAt ℂ D w := by
    filter_upwards [e1bor_eventually_im_ge 1] with w hw
    have hw0 : 0 < w.im := by linarith
    exact ((hDdiff w hw0).differentiableAt (hU.mem_nhds hw0)).congr_of_eventuallyEq (hDeq w hw0)
  obtain ⟨M, hM0, hM⟩ := e1bor_im_le_linear hf hm hper
  have hDbd : ∀ w : ℂ, 1 ≤ w.im → ‖D w‖ ≤ 2 * M := by
    intro w hw
    have hw0 : 0 < w.im := by linarith
    show ‖e1bor_ext (fun z : ℍ ↦ deriv F z) w‖ ≤ _
    rw [e1bor_ext_coe' hw0]
    have h1 := e1bor_norm_deriv_le hf ⟨w, hw0⟩
    have h2 := hM ⟨w, hw0⟩ hw
    calc ‖deriv F w‖ ≤ 2 * (f ⟨w, hw0⟩).im / w.im := h1
      _ ≤ 2 * (M * w.im) / w.im := by gcongr; exact h2
      _ = 2 * M := by field_simp
  have hDbdd : BoundedAtFilter (comap Complex.im atTop) D := by
    refine IsBigO.of_bound (2 * M) ?_
    filter_upwards [e1bor_eventually_im_ge 1] with w hw
    simpa using hDbd w hw
  set ℓ' := Function.Periodic.cuspFunction m D 0
  obtain ⟨C, hC, R, hR⟩ := e1bor_bound_of_isBigO
    (Function.Periodic.exp_decay_sub_of_bounded_at_inf hm hDper hDhol hDbdd)
  -- the slope: `ℓ' = c / m`
  have hslope : ℓ' = c / m := by
    by_contra hne
    have hδ : 0 < ‖(c : ℂ) - ℓ' * m‖ := by
      refine norm_pos_iff.mpr fun h ↦ hne ?_
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      linear_combination -h
    have ht : Tendsto (fun y : ℝ ↦ C * m * Real.exp (-2 * π * y / m)) atTop (𝓝 (C * m * 0)) := by
      refine tendsto_const_nhds.mul ?_
      have : Tendsto (fun y : ℝ ↦ 2 * π / m * y) atTop atTop :=
        tendsto_id.const_mul_atTop (by positivity)
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun y ↦ ?_
      simp only [Function.comp_apply]
      congr 1; ring
    rw [mul_zero] at ht
    obtain ⟨y, hy1, hy2⟩ := ((ht.eventually (gt_mem_nhds hδ)).and
      (eventually_ge_atTop (max R 1))).exists
    have hy0 : 0 < y := by linarith [le_max_right R 1]
    -- mean value on the horizontal segment `[iy, iy + m]`
    set ψ : ℝ → ℂ := fun t ↦ F (t + y * I) - ℓ' * (t + y * I)
    have hψ : ∀ t ∈ Icc (0 : ℝ) m, HasDerivWithinAt ψ (D (t + y * I) - ℓ') (Icc 0 m) t := by
      intro t _
      have hw0 : 0 < ((t : ℂ) + y * I).im := by simpa using hy0
      have h1 : HasDerivAt F (deriv F (t + y * I)) (t + y * I) :=
        ((hFdiff _ hw0).differentiableAt (hU.mem_nhds hw0)).hasDerivAt
      have hin : HasDerivAt (fun u : ℂ ↦ u + y * I) 1 (t : ℂ) := (hasDerivAt_id _).add_const _
      have h2 := (HasDerivAt.comp (t : ℂ) (h₂ := F) (h := fun u : ℂ ↦ u + y * I) h1 hin).sub
        (hin.const_mul ℓ')
      have h3 := h2.comp_ofReal
      convert h3.hasDerivWithinAt using 1
      all_goals first
        | rfl
        | (rw [(hDeq _ hw0).eq_of_nhds]; ring)
    have hbound : ∀ t ∈ Ico (0 : ℝ) m, ‖D (t + y * I) - ℓ'‖ ≤ C * Real.exp (-2 * π * y / m) := by
      intro t _
      have := hR (t + y * I) (by simpa using (le_max_left R 1).trans hy2)
      simpa using this
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hψ hbound m ⟨hm.le, le_rfl⟩
    have hψm : ψ m - ψ 0 = c - ℓ' * m := by
      simp only [ψ, Complex.ofReal_zero, zero_add]
      have hw0 : 0 < ((y : ℂ) * I).im := by simpa using hy0
      have hthis : F (y * I + m) = F (y * I) + c := e1bor_ext_add hper (y * I) hw0
      rw [show (m : ℂ) + y * I = y * I + m by ring, hthis]
      ring
    rw [hψm, sub_zero] at hmv
    have : C * Real.exp (-2 * π * y / m) * m = C * m * Real.exp (-2 * π * y / m) := by ring
    linarith
  -- `G = f - (c/m) z` is periodic, holomorphic and bounded near `i∞`
  set G : ℂ → ℂ := fun w ↦ if 0 < w.im then F w - (c / m) * w else 0 with hG
  have hGeq : ∀ w : ℂ, 0 < w.im → G =ᶠ[𝓝 w] fun u ↦ F u - (c / m) * u := fun w hw ↦ by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp only [G, show 0 < u.im from hu, ↓reduceIte]
  have hGder : ∀ w : ℂ, 0 < w.im → HasDerivAt G (D w - ℓ') w := by
    intro w hw
    have h1 : HasDerivAt F (deriv F w) w :=
      ((hFdiff w hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ F u - (c / m) * u) (deriv F w - (c / m) * 1) w :=
      h1.sub ((hasDerivAt_id w).const_mul ((c : ℂ) / m))
    have h3 := h2.congr_of_eventuallyEq (hGeq w hw)
    rwa [mul_one, ← (hDeq w hw).eq_of_nhds, ← hslope] at h3
  have hGper : Function.Periodic G m := by
    intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + m).im := by simpa using hw
      simp only [G, hw, hw', ↓reduceIte]
      have hthis : F (w + m) = F w + c := e1bor_ext_add hper w hw
      rw [hthis]
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      ring
    · have hw' : ¬ 0 < (w + m).im := by simpa using hw
      simp [G, hw]
  have hGhol : ∀ᶠ w in comap Complex.im atTop, DifferentiableAt ℂ G w := by
    filter_upwards [e1bor_eventually_im_ge 1] with w hw
    exact (hGder w (by linarith)).differentiableAt
  set R₁ := max R 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨K, hK⟩ : ∃ K, ∀ x : ℝ, ‖G (x + R₁ * I)‖ ≤ K := by
    have hcont : Continuous fun x : ℝ ↦ G (x + R₁ * I) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hw : 0 < ((x : ℂ) + R₁ * I).im := by simpa using hR₁
      exact ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ) + R₁ * I) (hGder _ hw).continuousAt
        (by fun_prop)
    have hperx : Function.Periodic (fun x : ℝ ↦ G (x + R₁ * I)) m := by
      intro x
      simp only
      rw [show ((x + m : ℝ) : ℂ) + R₁ * I = ((x : ℂ) + R₁ * I) + m by push_cast; ring, hGper]
    obtain ⟨K, hK⟩ := (hperx.isBounded_of_continuous hm.ne' hcont).exists_norm_le
    exact ⟨K, fun x ↦ hK _ ⟨x, rfl⟩⟩
  have hGbd : ∀ w : ℂ, R₁ ≤ w.im → ‖G w‖ ≤ K + C * m / (2 * π) := by
    intro w hw
    set x := w.re
    set φ : ℝ → ℂ := fun t ↦ G (x + t * I) - G (x + R₁ * I)
    set B : ℝ → ℝ := fun t ↦ C * m / (2 * π) *
      (Real.exp (-2 * π * R₁ / m) - Real.exp (-2 * π * t / m))
    have hB : ∀ t, HasDerivAt B (C * Real.exp (-2 * π * t / m)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * π * t / m) (-2 * π / m) t := by
        simpa using ((hasDerivAt_id t).const_mul (-2 * π)).div_const m
      have h2 := ((Real.hasDerivAt_exp _).comp t h1).const_sub (Real.exp (-2 * π * R₁ / m))
      have h3 := h2.const_mul (C * m / (2 * π))
      refine h3.congr_deriv ?_
      have := hm.ne'
      have := Real.pi_pos.ne'
      field_simp
    have hφ : ∀ t ∈ Ico R₁ w.im, HasDerivWithinAt φ ((D (x + t * I) - ℓ') * I) (Ici t) t := by
      intro t ht
      have ht0 : 0 < ((x : ℂ) + t * I).im := by
        simpa using lt_of_lt_of_le hR₁ ht.1
      have hin : HasDerivAt (fun u : ℂ ↦ x + u * I) I (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ)
      have h1 := ((HasDerivAt.comp (t : ℂ) (h₂ := G) (h := fun u : ℂ ↦ x + u * I)
        (hGder _ ht0) hin).sub_const (G (x + R₁ * I))).comp_ofReal
      exact h1.hasDerivWithinAt
    have hbnd : ∀ t ∈ Ico R₁ w.im, ‖(D (x + t * I) - ℓ') * I‖ ≤ C * Real.exp (-2 * π * t / m) := by
      intro t ht
      rw [norm_mul, Complex.norm_I, mul_one]
      have := hR (x + t * I) (by simpa using (le_max_left R 1).trans ht.1)
      simpa using this
    have hcφ : ContinuousOn φ (Icc R₁ w.im) := by
      intro t ht
      have ht0 : 0 < ((x : ℂ) + t * I).im := by
        simpa using lt_of_lt_of_le hR₁ ht.1
      exact ((ContinuousAt.comp (f := fun t : ℝ ↦ (x : ℂ) + t * I) (hGder _ ht0).continuousAt
        (by fun_prop)).sub continuousAt_const).continuousWithinAt
    have hφa : ‖φ R₁‖ ≤ B R₁ := by simp [φ, B]
    have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcφ hφ hφa hB hbnd
      ⟨hw, le_rfl⟩
    have hBle : B w.im ≤ C * m / (2 * π) := by
      have h1 : Real.exp (-2 * π * R₁ / m) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_pos (mul_pos two_pos Real.pi_pos) hR₁
        rw [neg_mul, neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 := Real.exp_pos (-2 * π * w.im / m)
      simp only [B]
      have hc : 0 ≤ C * m / (2 * π) := by positivity
      nlinarith
    have hw' : G w = G (x + w.im * I) := by rw [Complex.re_add_im]
    calc ‖G w‖ = ‖φ w.im + G (x + R₁ * I)‖ := by rw [hw']; simp [φ]
      _ ≤ ‖φ w.im‖ + ‖G (x + R₁ * I)‖ := norm_add_le _ _
      _ ≤ C * m / (2 * π) + K := add_le_add (hmain.trans hBle) (hK x)
      _ = K + C * m / (2 * π) := add_comm _ _
  have hGbdd : BoundedAtFilter (comap Complex.im atTop) G := by
    refine IsBigO.of_bound (K + C * m / (2 * π)) ?_
    filter_upwards [e1bor_eventually_im_ge R₁] with w hw
    simpa using hGbd w hw
  obtain ⟨C₂, -, R₂, hR₂⟩ := e1bor_bound_of_isBigO
    (Function.Periodic.exp_decay_sub_of_bounded_at_inf hm hGper hGhol hGbdd)
  refine ⟨Function.Periodic.cuspFunction m G 0, C₂, R₂, fun z hz ↦ ?_⟩
  have h := hR₂ z hz
  have hGz : G z = f z - (c / m) * z := by
    simp only [G, F]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using z.im_pos)), e1bor_ext_coe]
  rwa [hGz] at h

end Orbit

end HodgeLean.Foundations.Program
