module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift

@[expose] public section

/-! # Explicit bounds for the specified principal covering coordinates -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The real part of the specified logarithmic lift is the principal
argument divided by the period of the exponential covering.
Source: Mathlib `Function.Periodic.invQParam`; the principal complex logarithm. -/
theorem boundary_invQParam_re (q : ℂ) :
    (Function.Periodic.invQParam 1 q).re = q.arg / (2 * Real.pi) := by
  simp [Function.Periodic.invQParam, ← div_div, Complex.div_I, Complex.mul_re,
    Complex.log_im, div_eq_mul_inv]
  ring

#print axioms boundary_invQParam_re

/-- The specified principal lift lies in a fixed real fundamental strip.
Source: the principal argument bound `Complex.abs_arg_le_pi`. -/
theorem boundary_principalLift_re_bound {n : ℕ} (u : boundary_punctured n) (i : Fin n) :
    |(boundary_principalLift u i).re| ≤ 1 := by
  change |(Function.Periodic.invQParam 1 (u.val i)).re| ≤ 1
  rw [boundary_invQParam_re, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  have h := Complex.abs_arg_le_pi (u.val i)
  linarith [Real.pi_pos]

#print axioms boundary_principalLift_re_bound

/-- A neighborhood of any point of the unit polydisc has a uniform positive
lower bound for all principal covering heights on its punctured part.
Source: Schmid, Invent. Math. 22 (1973), §4, logarithmic covering;
continuity of the norm and monotonicity of the real logarithm. -/
theorem boundary_principalLift_eventual_floor {n : ℕ} (x : Fin n → ℂ)
    (hx : ∀ j, ‖x j‖ < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : boundary_punctured n in
      comap Subtype.val (𝓝 x), ∀ j, a ≤ (boundary_principalLift u j).im := by
  have hxnorm : ‖x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hx
  obtain ⟨ρ, hxρ, hρ⟩ := exists_between hxnorm
  have hρpos : 0 < ρ := (norm_nonneg x).trans_lt hxρ
  let a := -1 / (2 * Real.pi) * Real.log ρ
  have ha : 0 < a := mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (Real.log_neg hρpos hρ)
  refine ⟨a, ha, ?_⟩
  have hnorm : ∀ᶠ u : boundary_punctured n in comap Subtype.val (𝓝 x), ‖u.val‖ < ρ :=
    (continuous_norm.continuousAt.tendsto.comp tendsto_comap).eventually (gt_mem_nhds hxρ)
  filter_upwards [hnorm] with u hu
  intro j
  change a ≤ (Function.Periodic.invQParam 1 (u.val j)).im
  rw [Function.Periodic.im_invQParam]
  exact mul_le_mul_of_nonpos_left
    (Real.log_le_log (u.property j).1 ((norm_le_pi_norm u.val j).trans hu.le))
    (le_of_lt (div_neg_of_neg_of_pos (by norm_num) (by positivity)))

#print axioms boundary_principalLift_eventual_floor

/-- At a vanishing base coordinate the specified principal covering height
tends to infinity along the punctured polydisc.
Source: Mathlib `Function.Periodic.invQParam_tendsto`; Schmid,
Invent. Math. 22 (1973), §4, exponential covering. -/
theorem boundary_principalLift_height_tendsto {n : ℕ} (x : Fin n → ℂ) (i : Fin n)
    (hi : x i = 0) :
    Tendsto (fun u : boundary_punctured n ↦ (boundary_principalLift u i).im)
      (comap Subtype.val (𝓝 x)) atTop := by
  have ht : Tendsto (fun u : boundary_punctured n ↦ u.val i)
      (comap Subtype.val (𝓝 x)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Function.comp_def, hi] using
        ((continuous_apply (A := fun _ : Fin n ↦ ℂ) i).continuousAt (x := x)).tendsto.comp
          (tendsto_comap (f := (Subtype.val : boundary_punctured n → Fin n → ℂ)))
    · exact Eventually.of_forall (fun u ↦ norm_pos_iff.mp (u.property i).1)
  have hh := (Function.Periodic.invQParam_tendsto (h := 1) zero_lt_one).comp ht
  exact tendsto_comap_iff.mp hh

#print axioms boundary_principalLift_height_tendsto

/-- Principal covering heights at the nonvanishing coordinates of a fixed
base point are eventually bounded by one common finite constant.
Source: continuity of the real logarithm away from zero; Schmid,
Invent. Math. 22 (1973), §4, logarithmic covering. -/
theorem boundary_principalLift_eventual_finite_height_bound {n : ℕ} (x : Fin n → ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ u : boundary_punctured n in comap Subtype.val (𝓝 x),
      ∀ j, x j ≠ 0 → (boundary_principalLift u j).im ≤ B := by
  let b := fun j : Fin n ↦ -1 / (2 * Real.pi) * Real.log ‖x j‖
  let B := 1 + ∑ j, |b j|
  have hsum : 0 ≤ ∑ j, |b j| := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  apply eventually_all.mpr
  intro j
  by_cases hj : x j = 0
  · exact Eventually.of_forall (fun _ h ↦ (h hj).elim)
  have hcont : ContinuousAt (fun y : Fin n → ℂ ↦
      -1 / (2 * Real.pi) * Real.log ‖y j‖) x :=
    continuousAt_const.mul ((continuous_apply j).continuousAt.norm.log (norm_ne_zero_iff.mpr hj))
  have ht := hcont.tendsto.comp (tendsto_comap (f := (Subtype.val : boundary_punctured n → _)))
  have hev : ∀ᶠ u : boundary_punctured n in comap Subtype.val (𝓝 x),
      -1 / (2 * Real.pi) * Real.log ‖u.val j‖ < b j + 1 :=
    ht.eventually (gt_mem_nhds (lt_add_one (b j)))
  filter_upwards [hev] with u hu _
  change (Function.Periodic.invQParam 1 (u.val j)).im ≤ B
  rw [Function.Periodic.im_invQParam]
  have hb : |b j| ≤ ∑ k, |b k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ j)
  dsimp [B]
  linarith [le_abs_self (b j)]

#print axioms boundary_principalLift_eventual_finite_height_bound

end HodgeLean.Foundations.Program
