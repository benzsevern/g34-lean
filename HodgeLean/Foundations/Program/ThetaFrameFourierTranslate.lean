module

public import HodgeLean.Foundations.Program.ThetaFrameFourierUniqueness
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.Liouville

/-! # Translation of torus Fourier coefficients for periodic entire functions

For a `ℤ^ι`-periodic entire function `h` on `ι → ℂ`, the integral of `h (x + v)` over the real
unit cube does not depend on `v ∈ ℂ^ι`. For real `v` this is translation invariance of the Haar
measure of the torus (through Mathlib's `UnitAddTorus.mFourierCoeff_eq_integral` at two base
points). For a complex shift along one coordinate, `z ↦ ∫ h (x + z e_j)` is constant on real
translates; if it is complex differentiable (the input `hB`, differentiation under the integral),
its derivative vanishes, so it is constant. The differentiability is differentiation under the
integral sign, with the derivative bounded by the Cauchy estimate on circles of radius `1`.
Applied to `h = g · exp (-2πi n·w)` this is the translation rule for the Fourier coefficients of
`g`. -/

@[expose] public noncomputable section

namespace HodgeLean.Foundations.Program

namespace ThetaFrameFourierTranslate

/-- The `0`-th torus Fourier coefficient as an integral over any unit box.
Source: Mathlib `UnitAddTorus.mFourierCoeff_eq_integral`, `UnitAddTorus.mFourier_zero`. -/
theorem mFourierCoeff_zero_eq {ι : Type*} [Fintype ι] (H : C(UnitAddTorus ι, ℂ)) (a : ι → ℝ) :
    UnitAddTorus.mFourierCoeff H 0 =
      ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)},
        H (fun i ↦ (x i : AddCircle (1 : ℝ))) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ 0 a, neg_zero, UnitAddTorus.mFourier_zero]
  congr 1
  funext x
  rw [ContinuousMap.one_apply, one_smul]

/-- The real unit box, up to a null set.
Source: Mathlib `Measure.univ_pi_Ioc_ae_eq_Icc`. -/
theorem box_ae_eq {ι : Type*} [Fintype ι] :
    ({x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)}) =ᵐ[MeasureTheory.volume]
      Set.Icc (0 : ι → ℝ) 1 := by
  have hset : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
      Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, zero_add, Set.mem_pi, Set.mem_univ, true_imp_iff]
  rw [hset]
  exact MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc (f := (0 : ι → ℝ)) (g := 1)

/-- Real translation invariance of unit-cube integrals of periodic continuous functions.
Source: Haar measure of the torus; Mathlib `UnitAddTorus.mFourierCoeff_eq_integral`. -/
theorem integral_real_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (h : (ι → ℂ) → ℂ)
    (hc : Continuous h) (hper : ∀ j w, h (w + Pi.single j 1) = h w) (r : ι → ℝ) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + fun i ↦ (r i : ℂ)) =
      ∫ x in Set.Icc (0 : ι → ℝ) 1, h (fun i ↦ (x i : ℂ)) := by
  let H := ThetaFrameFourierUniqueness.torusLift h hc hper
  have hH : ∀ x : ι → ℝ, H (fun i ↦ (x i : AddCircle (1 : ℝ))) = h (fun i ↦ (x i : ℂ)) :=
    ThetaFrameFourierUniqueness.torusLift_apply h hc hper
  have h0 := mFourierCoeff_zero_eq H 0
  have hr := mFourierCoeff_zero_eq H r
  rw [← MeasureTheory.setIntegral_congr_set box_ae_eq,
    ← MeasureTheory.setIntegral_congr_set box_ae_eq]
  have hpre : (fun x : ι → ℝ ↦ x + r) ⁻¹' {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (r i) (r i + 1)} =
      {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply, Pi.zero_apply,
      zero_add]
    constructor
    · intro hx i
      constructor <;> linarith [(hx i).1, (hx i).2]
    · intro hx i
      constructor <;> linarith [(hx i).1, (hx i).2]
  have hemb :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume r).setIntegral_preimage_emb
    (MeasurableEquiv.addRight r).measurableEmbedding
    (fun x : ι → ℝ ↦ H (fun i ↦ (x i : AddCircle (1 : ℝ))))
    {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (r i) (r i + 1)}
  rw [hpre] at hemb
  have e1 : ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)},
      h ((fun i ↦ (x i : ℂ)) + fun i ↦ (r i : ℂ)) =
      ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)},
        H (fun i ↦ ((x + r) i : AddCircle (1 : ℝ))) := by
    congr 1
    funext x
    rw [hH]
    congr 1
    funext i
    simp only [Pi.add_apply, Complex.ofReal_add]
  have e2 : ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)},
      h (fun i ↦ (x i : ℂ)) =
      ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)},
        H (fun i ↦ (x i : AddCircle (1 : ℝ))) := by
    congr 1
    funext x
    rw [hH]
  rw [e1, e2, hemb, ← hr, h0]

/-- A function on `ℂ` that is complex differentiable and invariant under real translations is
constant.
Source: elementary (the complex derivative equals the real directional derivative). -/
theorem const_of_real_invariant (Ψ : ℂ → ℂ) (hΨ : Differentiable ℂ Ψ)
    (hinv : ∀ (z : ℂ) (t : ℝ), Ψ (z + t) = Ψ z) (z w : ℂ) : Ψ z = Ψ w := by
  refine is_const_of_deriv_eq_zero hΨ (fun z ↦ ?_) z w
  have h1 : HasDerivAt (fun t : ℝ ↦ Ψ (z + (t : ℂ))) (deriv Ψ z) 0 := by
    have hz : HasDerivAt Ψ (deriv Ψ z) (z + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]
      exact (hΨ z).hasDerivAt
    have hd : HasDerivAt (fun y : ℂ ↦ Ψ (z + y)) (deriv Ψ z) ((0 : ℝ) : ℂ) :=
      HasDerivAt.comp_const_add z _ hz
    exact hd.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ Ψ (z + (t : ℂ))) 0 0 := by
    have : (fun t : ℝ ↦ Ψ (z + (t : ℂ))) = fun _ ↦ Ψ z := funext (hinv z)
    rw [this]
    exact hasDerivAt_const _ _
  exact h1.unique h2

/-- Unit-cube integrals of periodic entire functions are invariant under complex translations,
given complex differentiability in the translation parameter.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of
Thm. 3.2.7, citation not checked against the text. -/
theorem integral_complex_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h → ∀ u : ι → ℂ, Differentiable ℂ
      (fun z : ℂ ↦ ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + z • u)))
    (h : (ι → ℂ) → ℂ) (hh : Differentiable ℂ h) (hper : ∀ j w, h (w + Pi.single j 1) = h w)
    (v : ι → ℂ) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + v) =
      ∫ x in Set.Icc (0 : ι → ℝ) 1, h (fun i ↦ (x i : ℂ)) := by
  classical
  -- one coordinate at a time
  have hstep : ∀ (u : ι → ℂ) (j : ι) (z : ℂ),
      ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + (u + z • Pi.single j 1)) =
        ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + u) := by
    intro u j z
    let k : (ι → ℂ) → ℂ := fun w ↦ h (w + u)
    have hk : Differentiable ℂ k := hh.comp (differentiable_id.add_const u)
    let Ψ : ℂ → ℂ := fun z ↦ ∫ x in Set.Icc (0 : ι → ℝ) 1,
      k ((fun i ↦ (x i : ℂ)) + z • Pi.single j 1)
    have hinv : ∀ (z : ℂ) (t : ℝ), Ψ (z + t) = Ψ z := by
      intro z t
      let k' : (ι → ℂ) → ℂ := fun w ↦ k (w + z • Pi.single j 1)
      have hk'c : Continuous k' := (hk.comp (differentiable_id.add_const _)).continuous
      have hk'per : ∀ i w, k' (w + Pi.single i 1) = k' w := by
        intro i w
        simp only [k', k]
        rw [show w + Pi.single i 1 + z • Pi.single j 1 + u =
          (w + z • Pi.single j 1 + u) + Pi.single i 1 by abel, hper]
      have := integral_real_shift k' hk'c hk'per (fun i ↦ t * (Pi.single j 1 : ι → ℝ) i)
      simp only [k'] at this
      simp only [Ψ]
      rw [← this]
      congr 1
      funext x
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Complex.ofReal_mul, Complex.ofReal_one]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hij, smul_eq_mul, mul_zero,
          Complex.ofReal_mul, Complex.ofReal_zero, add_zero]
    have hconst := const_of_real_invariant Ψ (hB k hk _) hinv z 0
    simp only [Ψ, k, zero_smul, add_zero] at hconst
    rw [← hconst]
    congr 1
    funext x
    congr 1
    abel
  have key : ∀ s : Finset ι,
      ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + ∑ j ∈ s, v j • Pi.single j 1) =
        ∫ x in Set.Icc (0 : ι → ℝ) 1, h (fun i ↦ (x i : ℂ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, add_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm (v a • Pi.single a 1), hstep, ih]
  have hv : ∑ j ∈ Finset.univ, v j • (Pi.single j 1 : ι → ℂ) = v := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hji
      rw [Pi.single_eq_of_ne' hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← key Finset.univ, hv]

/-- Unit-cube integrals of an entire function, translated along a fixed vector `u`, are complex
differentiable in the translation parameter: differentiation under the integral sign, with the
derivative bounded on a neighbourhood by the Cauchy estimate on circles of radius `1`.
Source: Mathlib `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`. -/
theorem integral_shift_differentiable {ι : Type*} [Fintype ι] (h : (ι → ℂ) → ℂ)
    (hh : Differentiable ℂ h) (u : ι → ℂ) :
    Differentiable ℂ
      (fun z : ℂ ↦ ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + z • u)) := by
  intro z₀
  let f : (ι → ℝ) → ℂ → ℂ := fun x z ↦ h ((fun i ↦ (x i : ℂ)) + z • u)
  have hfc : Continuous (Function.uncurry f) :=
    hh.continuous.comp ((continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_fst)).add (continuous_snd.smul continuous_const))
  have hfd : ∀ x, Differentiable ℂ (f x) := fun x ↦
    hh.comp ((differentiable_id.smul_const u).const_add _)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀ 2)).exists_bound_of_continuousOn
    hfc.continuousOn
  have hbound : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ z ∈ Metric.closedBall z₀ 1,
      ‖deriv (f x) z‖ ≤ M := by
    intro x hx z hz
    have hC : ∀ y ∈ Metric.sphere z 1, ‖f x y‖ ≤ M := by
      intro y hy
      refine hM (x, y) ⟨hx, ?_⟩
      rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hy
      rw [Metric.mem_closedBall] at hz
      linarith [dist_triangle y z z₀]
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hfd x).diffContOnCl hC
    rwa [div_one] at this
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ι → ℝ) 1)) (F := fun z x ↦ f x z)
    (x₀ := z₀) (bound := fun _ ↦ M) (F' := fun z x ↦ deriv (f x) z)
    (Metric.closedBall_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z ↦
      (hfc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hfc.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc)
    (((stronglyMeasurable_deriv_with_param hfc).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun x hx z hz ↦ hbound x hx z hz))
    ((continuous_const : Continuous fun _ : ι → ℝ ↦ M).continuousOn.integrableOn_compact
      isCompact_Icc)
    (Filter.Eventually.of_forall fun x z _ ↦ (hfd x z).hasDerivAt)
  exact hmain.2.differentiableAt

end ThetaFrameFourierTranslate

/-- **Translation of torus Fourier coefficients** (filled form of `torusFourierCoeff_translate`,
from complex differentiability of unit-cube integrals in the translation parameter `hB`). Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of Thm. 3.2.7; Mumford,
*Tata Lectures on Theta I* (1983), §II.1, citation not checked against the text. -/
theorem torusFourierCoeff_translate_of_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h → ∀ u : ι → ℂ, Differentiable ℂ
      (fun z : ℂ ↦ ∫ x in Set.Icc (0 : ι → ℝ) 1, h ((fun i ↦ (x i : ℂ)) + z • u)))
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (v : ι → ℂ) (n : ι → ℤ) :
    torusFourierCoeff (fun w ↦ g (w + v)) n =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i) * torusFourierCoeff g n := by
  let e : (ι → ℂ) → ℂ := fun w ↦ Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * w i))
  let h : (ι → ℂ) → ℂ := fun w ↦ g w * e w
  have he : Differentiable ℂ e := by
    have hlin : Differentiable ℂ (fun w : ι → ℂ ↦ ∑ i, (n i : ℂ) * w i) := by
      refine Differentiable.fun_sum fun i _ ↦ ?_
      exact (differentiable_apply i).const_mul _
    exact ((hlin.const_mul _).neg).cexp
  have hh : Differentiable ℂ h := hg.mul he
  have headd : ∀ w u, e (w + u) =
      e w * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * u i)) := by
    intro w u
    simp only [e, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hper' : ∀ j w, h (w + Pi.single j 1) = h w := by
    intro j w
    simp only [h]
    rw [hper, headd]
    have hs : ∑ i, (n i : ℂ) * (Pi.single j 1 : ι → ℂ) i = n j := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (n j : ℂ))) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-n j, by push_cast; ring⟩
    rw [hs, hexp, mul_one]
  have hshift := ThetaFrameFourierTranslate.integral_complex_shift hB h hh hper' v
  unfold torusFourierCoeff
  rw [← MeasureTheory.integral_const_mul]
  have hl : ∀ x : ι → ℝ, g ((fun i ↦ (x i : ℂ)) + v) *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i) *
        h ((fun i ↦ (x i : ℂ)) + v) := by
    intro x
    simp only [h]
    rw [headd]
    have hc : Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i) *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hex : e (fun i ↦ (x i : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) := rfl
    rw [hex]
    linear_combination (g ((fun i ↦ (x i : ℂ)) + v) *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)))) * hc.symm
  have hr : ∀ x : ι → ℝ, g (fun i ↦ (x i : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) =
      h (fun i ↦ (x i : ℂ)) := fun _ ↦ rfl
  simp only [hl, hr]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hshift]

/-- **Translation of torus Fourier coefficients** (filled form of `torusFourierCoeff_translate`).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of Thm. 3.2.7;
Mumford, *Tata Lectures on Theta I* (1983), §II.1, citation not checked against the text. -/
theorem torusFourierCoeff_translate_of_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (v : ι → ℂ) (n : ι → ℤ) :
    torusFourierCoeff (fun w ↦ g (w + v)) n =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i) * torusFourierCoeff g n :=
  torusFourierCoeff_translate_of_differentiable
    (fun h hh u ↦ ThetaFrameFourierTranslate.integral_shift_differentiable h hh u) g hg hper v n

end HodgeLean.Foundations.Program

#print axioms HodgeLean.Foundations.Program.ThetaFrameFourierTranslate.integral_real_shift
#print axioms HodgeLean.Foundations.Program.torusFourierCoeff_translate_of_differentiable
#print axioms HodgeLean.Foundations.Program.torusFourierCoeff_translate_of_periodic
