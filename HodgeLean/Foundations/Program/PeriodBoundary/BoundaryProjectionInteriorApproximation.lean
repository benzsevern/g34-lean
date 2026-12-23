module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionTruncationTail
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionPhasePin
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLiftBounds
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPinnedUntwist
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDescent

@[expose] public section


/-! # Uniform interior approximations at every boundary stratum -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- At every boundary stratum the actual descended reference projection
has continuous interior approximations with errors tending to zero.
The bound combines a summable height tail with an exponential phase error.
Source: Schmid, Invent. Math. 22 (1973), §8, exponential strip estimates
and their summation, with the covering of §4. -/
theorem boundary_projection_interior_approximation {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ < 1) (S : Finset (Fin n))
    (hS : ∀ j, j ∈ S ↔ x j = 0) (p : ℤ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ u : boundary_punctured n in comap Subtype.val (𝓝 x),
      ‖d1b_proj (boundary_descendedUntwist V z₀ u p) -
        d1b_proj (boundary_totalUntwist V z₀
          (boundary_basePin S ((m : ℝ) + 1) u.val) p)‖ ≤ e m := by
  obtain ⟨a, ha, hfloor⟩ := boundary_principalLift_eventual_floor x hx
  obtain ⟨d, hd, hdpos, N, htail⟩ :=
    boundary_simultaneous_projection_truncation_tail hn V z₀ hT p a ha
  obtain ⟨D, c, K, hc, hhalf, hK, hpin⟩ :=
    boundary_simultaneous_projection_phase_pin hn V z₀ hT p a ha
  obtain ⟨B, hB, hfinite⟩ := boundary_principalLift_eventual_finite_height_bound x
  let β := (Real.log 2 / 16) * c
  have hβ : 0 < β := by dsimp [β]; positivity
  let e := fun m : ℕ ↦ K * ((m : ℝ) + 2) ^ D * Real.exp (-β * ((m : ℝ) + 1))
  have he : Summable e := boundary_polynomial_exponential_blocks_summable D K β hβ
  refine ⟨fun m ↦ (∑' k : ℕ, d (k + m)) + e m, ?_, ?_⟩
  · simpa only [add_zero] using (tendsto_sum_nat_add d).add he.tendsto_atTop_zero
  obtain ⟨M, hM⟩ := exists_nat_gt (max a (max B (8 / c)))
  filter_upwards [eventually_ge_atTop (max N M)] with m hm
  have hNm : N ≤ m := (le_max_left N M).trans hm
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast (le_max_right N M).trans hm
  have hat : a ≤ (m : ℝ) + 1 := by linarith [le_max_left a (max B (8 / c))]
  have hBt : B ≤ (m : ℝ) + 1 := by
    linarith [le_max_right a (max B (8 / c)), le_max_left B (8 / c)]
  have hct : 8 ≤ c * ((m : ℝ) + 1) := by
    have hh : 8 / c ≤ (m : ℝ) + 1 := by
      linarith [le_max_right a (max B (8 / c)), le_max_right B (8 / c)]
    have hh' := (div_le_iff₀ hc).mp hh
    nlinarith
  have hhigh : ∀ᶠ u : boundary_punctured n in comap Subtype.val (𝓝 x),
      ∀ j, j ∈ S → (m : ℝ) + 1 ≤ (boundary_principalLift u j).im := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ S
    · exact ((boundary_principalLift_height_tendsto x j ((hS j).mp hj)).eventually
        (eventually_ge_atTop ((m : ℝ) + 1))).mono (fun _ hu _ ↦ hu)
    · exact Eventually.of_forall (fun _ hh ↦ (hj hh).elim)
  filter_upwards [hfloor, hfinite, hhigh] with u hu huf huh
  let z := boundary_principalLift u
  have hz : ∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im :=
    fun j ↦ ⟨boundary_principalLift_re_bound u j, hu j⟩
  have ht1 : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp := hpin ((m : ℝ) + 1) ht1 hat hct z S hz huh
    (fun j hj ↦ (huf j (fun hh ↦ hj ((hS j).mpr hh))).trans hBt)
  have hpe : K * ((m : ℝ) + 1) ^ D *
      Real.exp (-(Real.log 2 / 16) * (c * ((m : ℝ) + 1))) ≤ e m := by
    have hpow : ((m : ℝ) + 1) ^ D ≤ ((m : ℝ) + 2) ^ D :=
      pow_le_pow_left₀ (by positivity) (by linarith) D
    dsimp [e, β]
    rw [show -((Real.log 2 / 16) * c) * ((m : ℝ) + 1) =
      -(Real.log 2 / 16) * (c * ((m : ℝ) + 1)) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le)
      (Real.exp_pos _).le
  have hh := (norm_sub_le_norm_sub_add_norm_sub
    (d1b_proj (boundary_untwisted V z₀ z p))
    (d1b_proj (boundary_untwisted V z₀
      (boundary_heightClamp z ((m : ℝ) + 1) (by positivity)) p))
    (d1b_proj (boundary_untwisted V z₀
      (boundary_phasePin z S ((m : ℝ) + 1) (by positivity)) p))).trans
    (add_le_add (htail z hz m hNm) (hp.trans hpe))
  rw [boundary_phasePin_untwist_eq_basePin V z₀ hT u S ((m : ℝ) + 1) (by positivity) p] at hh
  exact hh

#print axioms boundary_projection_interior_approximation
end HodgeLean.Foundations.Program
