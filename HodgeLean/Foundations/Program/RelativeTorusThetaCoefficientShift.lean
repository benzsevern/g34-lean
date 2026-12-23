module

public import HodgeLean.Foundations.DivisorClassHodgeTorus
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Topology

namespace HodgeLean.Foundations

open MeasureTheory Set Filter

private theorem periodic_complex_integral_shift {g : ℕ}
    (G : (Fin g → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (hper : ∀ (m : Fin g → ℤ) z, G (z + fun i ↦ (m i : ℂ)) = G z)
    (v : Fin g → ℂ) :
    (∫ x in dct_cube 0, G ((fun i ↦ (x i : ℂ)) + v)) =
      ∫ x in dct_cube 0, G (fun i ↦ (x i : ℂ)) := by
  let lift (x : Fin g → ℝ) : Fin g → ℂ := fun i ↦ (x i : ℂ)
  have hlift : Continuous lift := by unfold lift; fun_prop
  let J (a : Fin g → ℂ) (u : Fin g → ℝ) (t : ℂ) :=
    ∫ x in dct_cube 0, G (lift x + a + t • lift u)
  have horizontal (a : Fin g → ℂ) (u : Fin g → ℝ) (t : ℂ) (r : ℝ) :
      J a u (t + (r : ℂ)) = J a u t := by
    let F : (Fin g → ℝ) → ℂ := fun x ↦ G (lift x + a + t • lift u)
    have hF : dct_Periodic F := by
      intro m x
      have heq : lift (x + fun i ↦ (m i : ℝ)) + a + t • lift u =
          (lift x + a + t • lift u) + fun i ↦ (m i : ℂ) := by
        funext i
        simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_intCast]
        ring
      exact (congrArg G heq).trans (hper m _)
    have hshift := dct_coeff_shift hF (r • u) 0
    simp only [dct_coeff, neg_zero, dct_char, Pi.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, mul_zero, Complex.exp_zero, one_mul] at hshift
    have htranslate (x : Fin g → ℝ) :
        G (lift x + a + (t + (r : ℂ)) • lift u) = F (x + r • u) := by
      congr 1
      funext i
      simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
      ring
    exact (congrArg (fun f : (Fin g → ℝ) → ℂ ↦ ∫ x in dct_cube 0, f x)
      (funext htranslate)).trans hshift
  have derivative (a : Fin g → ℂ) (u : Fin g → ℝ) (t : ℂ) :
      HasDerivAt (J a u) 0 t := by
    let φ (s : ℂ) (x : Fin g → ℝ) := G (lift x + a + s • lift u)
    let ψ (s : ℂ) (x : Fin g → ℝ) := fderiv ℂ G (lift x + a + s • lift u) (lift u)
    have hφ : Continuous (Function.uncurry φ) := by
      exact hG.continuous.comp ((hlift.comp continuous_snd).add continuous_const |>.add
        (continuous_fst.smul continuous_const))
    have hG' : ContDiff ℂ 1 G := contDiff_iff_contDiffAt.mpr fun z ↦
      (AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn_fin
        isOpen_univ hG.differentiableOn z (mem_univ _)).contDiffAt
    have hψ : Continuous (Function.uncurry ψ) :=
      ((hG'.continuous_fderiv one_ne_zero).comp
        (((hlift.comp continuous_snd).add continuous_const).add
          (continuous_fst.smul continuous_const))).clm_apply continuous_const
    let K : Set (ℂ × (Fin g → ℝ)) :=
      Metric.closedBall t 1 ×ˢ Icc 0 1
    have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
    have hsub : dct_cube (0 : Fin g → ℝ) ⊆ Icc 0 1 := by
      intro x hx
      refine ⟨fun i ↦ (hx i).1.le, fun i ↦ ?_⟩
      change x i ≤ (1 : ℝ)
      simpa only [Pi.zero_apply, zero_add] using (hx i).2
    let μ := volume.restrict (dct_cube (0 : Fin g → ℝ))
    haveI : IsFiniteMeasure μ := ⟨by
      change volume.restrict (dct_cube (0 : Fin g → ℝ)) univ < ⊤
      rw [Measure.restrict_apply_univ, dct_volume_cube]
      exact ENNReal.one_lt_top⟩
    have hmem : ∀ᵐ x ∂μ, x ∈ dct_cube (0 : Fin g → ℝ) :=
      ae_restrict_mem (dct_measurableSet_cube _)
    have hφs (s : ℂ) : Continuous (φ s) :=
      hφ.comp (continuous_const.prodMk continuous_id)
    have hψs : Continuous (ψ t) :=
      hψ.comp (continuous_const.prodMk continuous_id)
    have hdom : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t 1, ‖ψ s x‖ ≤ M := by
      filter_upwards [hmem] with x hx s hs
      exact hM (s, x) ⟨Metric.ball_subset_closedBall hs, hsub hx⟩
    have hdiff (s : ℂ) (x : Fin g → ℝ) : HasDerivAt (φ · x) (ψ s x) s := by
      have hline : HasDerivAt (fun z : ℂ ↦ lift x + a + z • lift u) (lift u) s := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (lift u)).const_add (lift x + a)
      exact (hG _).hasFDerivAt.comp_hasDerivAt s hline
    have hj := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := φ) (F' := ψ) (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s ↦ (hφs s).aestronglyMeasurable)
      (Integrable.of_bound (hφs t).aestronglyMeasurable N (by
        filter_upwards [hmem] with x hx
        exact hN (t, x) ⟨Metric.mem_closedBall_self zero_le_one, hsub hx⟩))
      hψs.aestronglyMeasurable hdom (integrable_const M)
      (Eventually.of_forall fun x s _ ↦ hdiff s x)).2
    have hreal : HasDerivAt (fun r : ℝ ↦ J a u (t + (r : ℂ)))
        (∫ x, ψ t x ∂μ) 0 := by
      have hline : HasDerivAt (fun r : ℝ ↦ t + (r : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasDerivAt.const_add t
      simpa only [one_smul, Function.comp_def] using
        hj.scomp_of_eq 0 hline (by simp)
    have hconst : HasDerivAt (fun r : ℝ ↦ J a u (t + (r : ℂ))) 0 0 := by
      rw [show (fun r : ℝ ↦ J a u (t + (r : ℂ))) = fun _ ↦ J a u t from
        funext (horizontal a u t)]
      exact hasDerivAt_const _ _
    rwa [hreal.unique hconst] at hj
  let u : Fin g → ℝ := fun i ↦ (v i).im
  let r : Fin g → ℝ := fun i ↦ (v i).re
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (derivative (lift r) u t).differentiableAt)
    (fun t ↦ (derivative (lift r) u t).deriv) Complex.I 0
  have hv : lift r + Complex.I • lift u = v := by
    funext i
    simpa only [lift, r, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm Complex.I] using Complex.re_add_im (v i)
  have h₁ : (∫ x in dct_cube 0, G (lift x + v)) = J (lift r) u Complex.I := by
    unfold J
    simp only [add_assoc, hv]
  have h₂ : J (lift r) u 0 = J 0 r (0 + ((1 : ℝ) : ℂ)) := by
    simp only [J, zero_smul, add_zero, zero_add, Complex.ofReal_one, one_smul]
  calc
    _ = J (lift r) u Complex.I := h₁
    _ = J (lift r) u 0 := hconst
    _ = J 0 r (0 + ((1 : ℝ) : ℂ)) := h₂
    _ = J 0 r 0 := horizontal 0 r 0 1
    _ = _ := by simp only [J, lift, zero_smul, add_zero]

/-- The normalized Fourier coefficient is invariant under a complex shift.
Differentiate the cube integral along a complex line and use real translation invariance
to show that its complex derivative vanishes.
Source: Grafakos, Classical Fourier Analysis, §3.1, and the Cauchy–Riemann equations. -/
theorem normalized_theta_coeff_shift
    {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (f : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hper : ∀ (m : Fin g → ℤ) z,
      f (fun i ↦ z i + (d i : ℂ) * (m i : ℂ)) = f z)
    (k : Fin g → ℤ) (w : Fin g → ℂ) :
    dct_coeff (fun x : Fin g → ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i, (k i : ℂ) * w i / (d i : ℂ)) *
      f (fun i ↦ (d i : ℂ) * (x i : ℂ) + w i)) k =
    dct_coeff (fun x : Fin g → ℝ ↦
      f (fun i ↦ (d i : ℂ) * (x i : ℂ))) k := by
  let v : Fin g → ℂ := fun i ↦ w i / (d i : ℂ)
  let χ (z : Fin g → ℂ) := -2 * Real.pi * Complex.I *
    ∑ i, (k i : ℂ) * z i
  let D (z : Fin g → ℂ) : Fin g → ℂ := fun i ↦ (d i : ℂ) * z i
  let G (z : Fin g → ℂ) := Complex.exp (χ z) * f (D z)
  have hχ : Differentiable ℂ χ := by unfold χ; fun_prop
  have hD : Differentiable ℂ D := by unfold D; fun_prop
  have hG : Differentiable ℂ G := hχ.cexp.mul (hf.comp hD)
  have hχadd (z y : Fin g → ℂ) : χ (z + y) = χ z + χ y := by
    simp only [χ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hDadd (z y : Fin g → ℂ) : D (z + y) = D z + D y := by
    funext i
    exact mul_add _ _ _
  have hGper (m : Fin g → ℤ) (z : Fin g → ℂ) :
      G (z + fun i ↦ (m i : ℂ)) = G z := by
    have hχm : χ (fun i ↦ (m i : ℂ)) =
        ((-∑ i, k i * m i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold χ
      push_cast
      ring
    change Complex.exp (χ (z + fun i ↦ (m i : ℂ))) *
      f (D (z + fun i ↦ (m i : ℂ))) = _
    rw [hχadd, hχm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hDadd]
    exact congrArg (Complex.exp (χ z) * ·) (hper m (D z))
  have hv : D v = w := by
    funext i
    have hi : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
    change (d i : ℂ) * (w i / (d i : ℂ)) = w i
    field_simp <;> ring
  have hχv : χ v = -2 * Real.pi * Complex.I *
      ∑ i, (k i : ℂ) * w i / (d i : ℂ) := by
    simp only [χ, v, mul_div_assoc]
  have hchar (x : Fin g → ℝ) : Complex.exp (χ (fun i ↦ (x i : ℂ))) =
      dct_char (-k) x := by
    simp only [dct_char, χ, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    congr 1
    ring
  have hlhs (x : Fin g → ℝ) : G ((fun i ↦ (x i : ℂ)) + v) =
      dct_char (-k) x * (Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i, (k i : ℂ) * w i / (d i : ℂ)) *
        f (fun i ↦ (d i : ℂ) * (x i : ℂ) + w i)) := by
    unfold G
    rw [hχadd, hDadd, hv, hχv, Complex.exp_add, hchar, mul_assoc]
    rfl
  have hrhs (x : Fin g → ℝ) : G (fun i ↦ (x i : ℂ)) =
      dct_char (-k) x * f (fun i ↦ (d i : ℂ) * (x i : ℂ)) := by
    unfold G
    rw [hchar]
  simpa only [dct_coeff, hlhs, hrhs] using periodic_complex_integral_shift G hG hGper v

#print axioms normalized_theta_coeff_shift

end HodgeLean.Foundations
