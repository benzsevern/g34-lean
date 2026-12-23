module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-!
# Track D1b: reparametrising and concatenating admissible curves

The speed of an admissible curve transforms as `‖(γ ∘ φ)'(s)‖ = |φ'(s)| ‖γ'(φ s)‖` under a
`C¹` change of parameter `φ` with values in `[0, 1]`. Reparametrising two curves by smooth steps
that are constant near the junction, their concatenation is again admissible, of length the sum
of the two lengths. This gives the triangle inequality for `d1b_dist`.
-/

noncomputable section

open Module Set Topology Filter MeasureTheory
open scoped TensorProduct ComplexConjugate ENNReal Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

/-! ### The smooth step -/

/-- `smoothTransition` is strictly increasing on `[0, 1]`.
Source: Hirsch, *Differential Topology* (1976), §2.2 (smooth step functions). -/
theorem PeriodDomainGeometryDist_smoothTransition_strictMonoOn :
    StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  have he : StrictMonoOn expNegInvGlue (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simp only [expNegInvGlue, not_le.mpr hx, not_le.mpr hy, if_false]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ hx hxy))
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [Real.smoothTransition.zero]
    exact Real.smoothTransition.pos_of_pos (by linarith)
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [Real.smoothTransition.one]
    exact Real.smoothTransition.lt_one_of_lt_one hxy
  have h1 : expNegInvGlue x < expNegInvGlue y := he hx0 (lt_trans hx0 hxy) hxy
  have h2 : expNegInvGlue (1 - y) < expNegInvGlue (1 - x) :=
    he (by simp; linarith) (by simp; linarith) (by linarith)
  have p1 := expNegInvGlue.pos_of_pos hx0
  have p2 := expNegInvGlue.pos_of_pos (show 0 < 1 - y by linarith)
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  nlinarith [mul_lt_mul'' h1 h2 p1.le p2.le]

/-! ### Homogeneity of the Griffiths--Schmid norm -/

/-- `‖a X‖² = a² ‖X‖²` for the Griffiths--Schmid norm and real `a`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3. -/
theorem PeriodDomainGeometryDist_gsNormSq_smul (G : d1b_Flag V) (a : ℝ)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    d1b_gsNormSq n Q G ((a : ℂ) • X) = a ^ 2 * d1b_gsNormSq n Q G X := by
  unfold d1b_gsNormSq
  simp only [map_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

theorem PeriodDomainGeometryDist_sqrt_gsNormSq_smul (G : d1b_Flag V) (a : ℝ)
    (D : Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ) :
    Real.sqrt (d1b_gsNormSq n Q G ((d1b_endCoord V).symm (a • D))) =
      |a| * Real.sqrt (d1b_gsNormSq n Q G ((d1b_endCoord V).symm D)) := by
  rw [show a • D = (a : ℂ) • D from (Complex.coe_smul a D).symm, map_smul,
    PeriodDomainGeometryDist_gsNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-! ### Reparametrisation -/

/-- The chart coordinates centred at `G`, with model `𝔫(σ G)`. -/
def PeriodDomainGeometryDist_coordAt (G : d1b_Flag V) :
    d1b_Flag V → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ :=
  fun H ↦ (d1b_chartInv Q G (d1b_conj G) H).1

/-- The chart coordinates of `γ` centred at `γ t`. -/
def PeriodDomainGeometryDist_coord (γ : ℝ → d1b_Flag V) (t : ℝ) :
    ℝ → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ :=
  fun s ↦ PeriodDomainGeometryDist_coordAt Q (γ t) (γ s)

/-- Local behaviour of a reparametrised curve: if `δ = γ ∘ φ` near `s`, with `φ` a `C¹`
function into `[0, 1]` and `γ` admissible at `φ s`, then `δ` is admissible at `s` and its
speed is `|φ'(s)|` times the speed of `γ` at `φ s`.
Source: do Carmo, *Riemannian Geometry*, ch. 1, §2 (reparametrisation of curves). -/
theorem PeriodDomainGeometryDist_reparam {γ δ : ℝ → d1b_Flag V} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hδ : δ =ᶠ[𝓝 s] γ ∘ φ)
    (hγ : ContDiffWithinAt ℝ 1 (PeriodDomainGeometryDist_coord Q γ (φ s)) (Icc 0 1) (φ s)) :
    ContDiffWithinAt ℝ 1 (PeriodDomainGeometryDist_coord Q δ s) (Icc 0 1) s ∧
      d1b_curveSpeed n Q δ s = |deriv φ s| * d1b_curveSpeed n Q γ (φ s) := by
  have hδs : δ s = γ (φ s) := hδ.eq_of_nhds
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun u _ ↦ hφI u
  have heq : PeriodDomainGeometryDist_coord Q δ s =ᶠ[𝓝 s]
      PeriodDomainGeometryDist_coord Q γ (φ s) ∘ φ := by
    filter_upwards [hδ] with u hu
    simp only [PeriodDomainGeometryDist_coord, Function.comp_apply, hδs, hu]
  have heq' := heq.filter_mono (nhdsWithin_le_nhds (s := Icc 0 1))
  have hcomp : ContDiffWithinAt ℝ 1 (PeriodDomainGeometryDist_coord Q γ (φ s) ∘ φ)
      (Icc 0 1) s := hγ.comp s hφ.contDiffAt.contDiffWithinAt hmaps
  refine ⟨hcomp.congr_of_eventuallyEq heq' heq.eq_of_nhds, ?_⟩
  have hd : derivWithin (PeriodDomainGeometryDist_coord Q δ s) (Icc 0 1) s =
      deriv φ s • derivWithin (PeriodDomainGeometryDist_coord Q γ (φ s)) (Icc 0 1) (φ s) := by
    rw [heq'.derivWithin_eq heq.eq_of_nhds,
      derivWithin.scomp s (hγ.differentiableWithinAt one_ne_zero)
        (hφ.differentiable one_ne_zero s).differentiableWithinAt hmaps,
      (hφ.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)]
  unfold d1b_curveSpeed
  rw [show (fun u ↦ (d1b_chartInv Q (δ s) (d1b_conj (δ s)) (δ u)).1) =
    PeriodDomainGeometryDist_coord Q δ s from rfl, hd, hδs,
    PeriodDomainGeometryDist_sqrt_gsNormSq_smul]
  rfl

/-! ### Change of variables along a step -/

/-- For a `C¹` step `φ`, strictly increasing from `0` to `1` on `[a, b] ⊆ [0, 1]` and with
vanishing derivative elsewhere on `[0, 1]`, `∫₀¹ |φ'| S ∘ φ = ∫₀¹ S`.
Source: Rudin, *Real and Complex Analysis*, Theorem 7.26 (change of variables). -/
theorem PeriodDomainGeometryDist_integral_step {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 1) (hmono : StrictMonoOn φ (Icc a b))
    (ha : φ a = 0) (hb : φ b = 1) (hzero : ∀ s ∈ Icc (0 : ℝ) 1 \ Icc a b, deriv φ s = 0)
    (S : ℝ → ℝ) : ∫ s in Icc 0 1, |deriv φ s| * S (φ s) = ∫ u in Icc 0 1, S u := by
  have himg : φ '' Icc a b = Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨ha ▸ hmono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1,
        hb ▸ hmono.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩
    · have := intermediate_value_Icc hab hφ.continuous.continuousOn
      rwa [ha, hb] at this
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
    (fun s hs ↦ by simp [hzero s hs]), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt) hmono.injOn]
  simp [smul_eq_mul]

/-! ### Concatenation -/

/-- The first step: `0` on `(-∞, 0]`, `1` on `[1/3, ∞)`. -/
def PeriodDomainGeometryDist_step₁ (s : ℝ) : ℝ := Real.smoothTransition (3 * s)

/-- The second step: `0` on `(-∞, 2/3]`, `1` on `[1, ∞)`. -/
def PeriodDomainGeometryDist_step₂ (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 2)

/-- The concatenation of `γ₁` and `γ₂`, each reparametrised by a step, so that the result is
constant near the junction `s = 1/2`.
Source: do Carmo, *Riemannian Geometry*, ch. 7, §2 (piecewise curves and the distance). -/
def PeriodDomainGeometryDist_concat (γ₁ γ₂ : ℝ → d1b_Flag V) (s : ℝ) : d1b_Flag V :=
  if s ≤ 1 / 2 then γ₁ (PeriodDomainGeometryDist_step₁ s) else γ₂ (PeriodDomainGeometryDist_step₂ s)

theorem PeriodDomainGeometryDist_step₁_contDiff : ContDiff ℝ 1 PeriodDomainGeometryDist_step₁ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem PeriodDomainGeometryDist_step₂_contDiff : ContDiff ℝ 1 PeriodDomainGeometryDist_step₂ :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem PeriodDomainGeometryDist_step₁_mem (u : ℝ) : PeriodDomainGeometryDist_step₁ u ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem PeriodDomainGeometryDist_step₂_mem (u : ℝ) : PeriodDomainGeometryDist_step₂ u ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem PeriodDomainGeometryDist_step₁_eq_one {u : ℝ} (hu : 1 / 3 ≤ u) :
    PeriodDomainGeometryDist_step₁ u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem PeriodDomainGeometryDist_step₂_eq_zero {u : ℝ} (hu : u ≤ 2 / 3) :
    PeriodDomainGeometryDist_step₂ u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem PeriodDomainGeometryDist_step₁_deriv {u : ℝ} (hu : 1 / 3 < u) :
    deriv PeriodDomainGeometryDist_step₁ u = 0 := by
  have : PeriodDomainGeometryDist_step₁ =ᶠ[𝓝 u] fun _ ↦ 1 := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact PeriodDomainGeometryDist_step₁_eq_one (le_of_lt hv)
  rw [this.deriv_eq, deriv_const]

theorem PeriodDomainGeometryDist_step₂_deriv {u : ℝ} (hu : u < 2 / 3) :
    deriv PeriodDomainGeometryDist_step₂ u = 0 := by
  have : PeriodDomainGeometryDist_step₂ =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact PeriodDomainGeometryDist_step₂_eq_zero (le_of_lt hv)
  rw [this.deriv_eq, deriv_const]

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_concat_eq₁ {γ₁ γ₂ : ℝ → d1b_Flag V} (h : γ₁ 1 = γ₂ 0) {s : ℝ}
    (hs : s < 2 / 3) :
    PeriodDomainGeometryDist_concat γ₁ γ₂ =ᶠ[𝓝 s] γ₁ ∘ PeriodDomainGeometryDist_step₁ := by
  filter_upwards [Iio_mem_nhds hs] with u hu
  simp only [PeriodDomainGeometryDist_concat, Function.comp_apply]
  split_ifs with h2
  · rfl
  · rw [PeriodDomainGeometryDist_step₂_eq_zero (le_of_lt hu),
      PeriodDomainGeometryDist_step₁_eq_one (by linarith [not_le.mp h2]), h]

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_concat_eq₂ {γ₁ γ₂ : ℝ → d1b_Flag V} (h : γ₁ 1 = γ₂ 0) {s : ℝ}
    (hs : 1 / 3 < s) :
    PeriodDomainGeometryDist_concat γ₁ γ₂ =ᶠ[𝓝 s] γ₂ ∘ PeriodDomainGeometryDist_step₂ := by
  filter_upwards [Ioi_mem_nhds hs] with u hu
  simp only [PeriodDomainGeometryDist_concat, Function.comp_apply]
  split_ifs with h2
  · rw [PeriodDomainGeometryDist_step₂_eq_zero (by linarith),
      PeriodDomainGeometryDist_step₁_eq_one (le_of_lt hu), h]
  · rfl

theorem PeriodDomainGeometryDist_speed_nonneg (γ : ℝ → d1b_Flag V) (t : ℝ) :
    0 ≤ d1b_curveSpeed n Q γ t := Real.sqrt_nonneg _

/-- Concatenation of admissible curves: an admissible curve from `γ₁ 0` to `γ₂ 1` whose length
is at most the sum of the lengths.
Source: do Carmo, *Riemannian Geometry*, ch. 7, §2. -/
theorem PeriodDomainGeometryDist_concat_spec {γ₁ γ₂ : ℝ → d1b_Flag V}
    (h₁ : d1b_IsAdmissible n Q f γ₁) (h₂ : d1b_IsAdmissible n Q f γ₂) (h : γ₁ 1 = γ₂ 0) :
    d1b_IsAdmissible n Q f (PeriodDomainGeometryDist_concat γ₁ γ₂) ∧
      PeriodDomainGeometryDist_concat γ₁ γ₂ 0 = γ₁ 0 ∧
      PeriodDomainGeometryDist_concat γ₁ γ₂ 1 = γ₂ 1 ∧
      ∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q (PeriodDomainGeometryDist_concat γ₁ γ₂) t ≤
        (∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ₁ t) +
          ∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ₂ t := by
  set δ := PeriodDomainGeometryDist_concat γ₁ γ₂
  have hφ₁ := PeriodDomainGeometryDist_step₁_contDiff
  have hφ₂ := PeriodDomainGeometryDist_step₂_contDiff
  have hloc₁ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s < 2 / 3) :=
    PeriodDomainGeometryDist_reparam n Q hφ₁ PeriodDomainGeometryDist_step₁_mem hs
      (PeriodDomainGeometryDist_concat_eq₁ h hs')
      (h₁.2.2 _ (PeriodDomainGeometryDist_step₁_mem s))
  have hloc₂ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : 1 / 3 < s) :=
    PeriodDomainGeometryDist_reparam n Q hφ₂ PeriodDomainGeometryDist_step₂_mem hs
      (PeriodDomainGeometryDist_concat_eq₂ h hs')
      (h₂.2.2 _ (PeriodDomainGeometryDist_step₂_mem s))
  have hcases (s : ℝ) : s < 2 / 3 ∨ 1 / 3 < s := by
    by_cases hs : s < 2 / 3
    · exact Or.inl hs
    · exact Or.inr (by linarith)
  -- admissibility
  have hadm : d1b_IsAdmissible n Q f δ := by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [δ, PeriodDomainGeometryDist_concat]
      split_ifs
      · exact h₁.1 _ (PeriodDomainGeometryDist_step₁_mem t)
      · exact h₂.1 _ (PeriodDomainGeometryDist_step₂_mem t)
    · rcases hcases t with ht' | ht'
      · have hc : ContinuousWithinAt (γ₁ ∘ PeriodDomainGeometryDist_step₁) (Icc 0 1) t :=
          (h₁.2.1 _ (PeriodDomainGeometryDist_step₁_mem t)).comp
            hφ₁.continuous.continuousWithinAt (fun u _ ↦ PeriodDomainGeometryDist_step₁_mem u)
        have he := PeriodDomainGeometryDist_concat_eq₁ h ht'
        exact hc.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
      · have hc : ContinuousWithinAt (γ₂ ∘ PeriodDomainGeometryDist_step₂) (Icc 0 1) t :=
          (h₂.2.1 _ (PeriodDomainGeometryDist_step₂_mem t)).comp
            hφ₂.continuous.continuousWithinAt (fun u _ ↦ PeriodDomainGeometryDist_step₂_mem u)
        have he := PeriodDomainGeometryDist_concat_eq₂ h ht'
        exact hc.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
    · rcases hcases t with ht' | ht'
      · exact (hloc₁ ht ht').1
      · exact (hloc₂ ht ht').1
  have h0 : δ 0 = γ₁ 0 := by
    simp [δ, PeriodDomainGeometryDist_concat, PeriodDomainGeometryDist_step₁,
      Real.smoothTransition.zero]
  have h1 : δ 1 = γ₂ 1 := by
    simp only [δ, PeriodDomainGeometryDist_concat, PeriodDomainGeometryDist_step₂]
    norm_num [Real.smoothTransition.one]
  refine ⟨hadm, h0, h1, ?_⟩
  -- the length
  set S := d1b_curveSpeed n Q δ
  set S₁ := d1b_curveSpeed n Q γ₁
  set S₂ := d1b_curveSpeed n Q γ₂
  set F₁ : ℝ → ℝ := fun s ↦ |deriv PeriodDomainGeometryDist_step₁ s| * S₁ (PeriodDomainGeometryDist_step₁ s)
  set F₂ : ℝ → ℝ := fun s ↦ |deriv PeriodDomainGeometryDist_step₂ s| * S₂ (PeriodDomainGeometryDist_step₂ s)
  have hF₁ : ∀ s ∈ Icc (0 : ℝ) 1, (Iic (1 / 2 : ℝ)).indicator S s = F₁ s := by
    intro s hs
    by_cases h2 : s ≤ 1 / 2
    · rw [indicator_of_mem (show s ∈ Iic (1 / 2 : ℝ) from h2)]
      exact (hloc₁ hs (by linarith)).2
    · rw [indicator_of_notMem (show s ∉ Iic (1 / 2 : ℝ) from h2)]
      simp [F₁, PeriodDomainGeometryDist_step₁_deriv (show 1 / 3 < s by linarith [not_le.mp h2])]
  have hF₂ : ∀ s ∈ Icc (0 : ℝ) 1, (Iic (1 / 2 : ℝ))ᶜ.indicator S s = F₂ s := by
    intro s hs
    by_cases h2 : s ≤ 1 / 2
    · rw [indicator_of_notMem (show s ∉ (Iic (1 / 2 : ℝ))ᶜ by simpa using h2)]
      simp [F₂, PeriodDomainGeometryDist_step₂_deriv (show s < 2 / 3 by linarith)]
    · rw [indicator_of_mem (show s ∈ (Iic (1 / 2 : ℝ))ᶜ by simpa using h2)]
      exact (hloc₂ hs (by linarith [not_le.mp h2])).2
  have hI₁ : ∫ s in Icc (0 : ℝ) 1, F₁ s = ∫ u in Icc (0 : ℝ) 1, S₁ u := by
    refine PeriodDomainGeometryDist_integral_step hφ₁ (a := 0) (b := 1 / 3) (by norm_num)
      (Icc_subset_Icc le_rfl (by norm_num)) ?_ ?_ ?_ ?_ S₁
    · intro x hx y hy hxy
      exact PeriodDomainGeometryDist_smoothTransition_strictMonoOn
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (by linarith)
    · simp [PeriodDomainGeometryDist_step₁, PeriodDomainGeometryDist_step₁, Real.smoothTransition.zero]
    · exact PeriodDomainGeometryDist_step₁_eq_one le_rfl
    · intro s hs
      exact PeriodDomainGeometryDist_step₁_deriv (by
        by_contra hc; replace hc := not_lt.mp hc; exact hs.2 ⟨hs.1.1, hc⟩)
  have hI₂ : ∫ s in Icc (0 : ℝ) 1, F₂ s = ∫ u in Icc (0 : ℝ) 1, S₂ u := by
    refine PeriodDomainGeometryDist_integral_step hφ₂ (a := 2 / 3) (b := 1) (by norm_num)
      (Icc_subset_Icc (by norm_num) le_rfl) ?_ ?_ ?_ ?_ S₂
    · intro x hx y hy hxy
      exact PeriodDomainGeometryDist_smoothTransition_strictMonoOn
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (by linarith)
    · exact PeriodDomainGeometryDist_step₂_eq_zero le_rfl
    · simp only [PeriodDomainGeometryDist_step₂, PeriodDomainGeometryDist_step₂]; norm_num [Real.smoothTransition.one]
    · intro s hs
      exact PeriodDomainGeometryDist_step₂_deriv (by
        by_contra hc; replace hc := not_lt.mp hc; exact hs.2 ⟨hc, hs.1.2⟩)
  have hS₁ : 0 ≤ ∫ t in (0 : ℝ)..1, S₁ t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ Real.sqrt_nonneg _
  have hS₂ : 0 ≤ ∫ t in (0 : ℝ)..1, S₂ t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ Real.sqrt_nonneg _
  by_cases hint : IntervalIntegrable S volume 0 1
  · have hint' : IntegrableOn S (Icc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint
    have hsplit : ∫ t in Icc (0 : ℝ) 1, S t =
        (∫ t in Icc (0 : ℝ) 1, (Iic (1 / 2 : ℝ)).indicator S t) +
          ∫ t in Icc (0 : ℝ) 1, (Iic (1 / 2 : ℝ))ᶜ.indicator S t := by
      rw [← integral_add (hint'.indicator measurableSet_Iic)
        (hint'.indicator measurableSet_Iic.compl)]
      congr 1
      funext t
      exact (congrFun (indicator_self_add_compl _ S) t).symm
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hsplit,
      setIntegral_congr_fun measurableSet_Icc hF₁, setIntegral_congr_fun measurableSet_Icc hF₂,
      hI₁, hI₂]
  · rw [intervalIntegral.integral_undef hint]
    linarith

/-- The triangle inequality for the Griffiths--Schmid distance.
Source: do Carmo, *Riemannian Geometry*, ch. 7, Proposition 2.5. -/
theorem PeriodDomainGeometryDist_dist_triangle (G₁ G₂ G₃ : d1b_Flag V) :
    d1b_dist n Q f G₁ G₃ ≤ d1b_dist n Q f G₁ G₂ + d1b_dist n Q f G₂ G₃ := by
  unfold d1b_dist
  refine ENNReal.le_iInf_add_iInf fun γ₁ γ₂ ↦ ENNReal.le_iInf_add_iInf fun h₁ h₂ ↦ ?_
  obtain ⟨hadm, h0, h1, hle⟩ :=
    PeriodDomainGeometryDist_concat_spec n Q f h₁.1 h₂.1 (h₁.2.2.trans h₂.2.1.symm)
  refine (iInf₂_le (PeriodDomainGeometryDist_concat γ₁ γ₂)
    ⟨hadm, h0.trans h₁.2.1, h1.trans h₂.2.2⟩).trans ?_
  exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le

end HodgeLean.Foundations.Program
