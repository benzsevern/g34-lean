module

public import HodgeLean.Foundations.Program.G34Native.PeripheralWedgeRealAxis
public import HodgeLean.Foundations.Program.G34Native.PeripheralConeFanBound
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardMarks
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder

@[expose] public section

/-! # Puncture avoidance on standard triangles away from their apex -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every finite standard mark has radial size strictly less than one. -/
theorem peripheral_standard_mark_fan_size (n : ℕ) (j : Fin (n + 1)) :
    peripheralFanSize (((n : ℝ) + 1) / 2) (peripheralStandardMark n j : ℂ) < 1 := by
  simp only [peripheralFanSize, Complex.ofReal_re, Complex.ofReal_im, abs_zero,
    zero_div, add_zero]
  exact (div_lt_one (by positivity)).mpr (peripheral_standard_mark_bound n j)

/-- Every non-apex standard-width cone point avoids all standard punctures. -/
theorem peripheral_standard_cone_avoids (n : ℕ) (k : ℝ) (hk : k ≠ 0)
    (hkR : |k| = (n : ℝ) + 1) (a : StdSimplex ℝ (Fin 3)) (ha : a.weights 1 < 1) :
    peripheralStandardCone k hk a ∉ Set.range (peripheralStandardBranch n) := by
  obtain ⟨w, hw, hsize⟩ := peripheral_cone_fan_bound (((n : ℝ) + 1) / 2) k
    (by positivity) hk (by rw [hkR]; ring) a ha
  rintro ⟨j, hj⟩
  by_cases hj' : j.val < n + 1
  · simp only [peripheralStandardBranch, dif_pos hj'] at hj
    have hpoint := OnePoint.coe_injective (hj.trans hw)
    rw [← hpoint] at hsize
    exact (not_lt_of_ge hsize) (peripheral_standard_mark_fan_size n ⟨j.val, hj'⟩)
  · simp only [peripheralStandardBranch, dif_neg hj'] at hj
    exact OnePoint.coe_ne_infty _ (hw.symm.trans hj.symm)

/-- All points of a standard triangle other than its branch vertex avoid every puncture. -/
theorem peripheral_standard_triangle_avoids (n : ℕ) (τ : hg2_Tri Unit (n + 2))
    (a : StdSimplex ℝ (Fin 3)) (ha : a.weights 1 < 1) :
    peripheralStandardTriangle n τ a ∉ Set.range (peripheralStandardBranch n) := by
  rcases τ with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · by_cases hi : i.val < n + 1
    · rintro ⟨j, hj⟩
      by_cases hj' : j.val < n + 1
      · simp only [peripheralStandardBranch, dif_pos hj', peripheralStandardTriangle,
          dif_pos hi, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hj
        exact peripheral_standard_wedge_A_no_mark n i hi a ha ⟨j.val, hj'⟩
          (OnePoint.coe_injective hj).symm
      · simp only [peripheralStandardBranch, dif_neg hj', peripheralStandardTriangle,
          dif_pos hi, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hj
        exact OnePoint.coe_ne_infty _ hj.symm
    · simpa only [peripheralStandardTriangle, dif_neg hi] using
        peripheral_standard_cone_avoids n ((n : ℝ) + 1) (by positivity)
          (abs_of_pos (by positivity)) a ha
  · by_cases hi : i.val < n + 1
    · rintro ⟨j, hj⟩
      by_cases hj' : j.val < n + 1
      · simp only [peripheralStandardBranch, dif_pos hj', peripheralStandardTriangle,
          dif_pos hi, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hj
        exact peripheral_standard_wedge_B_no_mark n i hi a ha ⟨j.val, hj'⟩
          (OnePoint.coe_injective hj).symm
      · simp only [peripheralStandardBranch, dif_neg hj', peripheralStandardTriangle,
          dif_pos hi, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hj
        exact OnePoint.coe_ne_infty _ hj.symm
    · simpa only [peripheralStandardTriangle, dif_neg hi] using
        peripheral_standard_cone_avoids n (-((n : ℝ) + 1))
          (neg_ne_zero.mpr (by positivity))
          (by rw [abs_neg, abs_of_pos (by positivity)]) a ha

#print axioms peripheral_standard_mark_fan_size
#print axioms peripheral_standard_cone_avoids
#print axioms peripheral_standard_triangle_avoids
end HodgeLean.Foundations.Program.G34Native
