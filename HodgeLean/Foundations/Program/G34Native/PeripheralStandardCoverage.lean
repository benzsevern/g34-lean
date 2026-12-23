module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConeCoverage
public import HodgeLean.Foundations.Program.G34Native.PeripheralFanInterior
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInterval

@[expose] public section

/-! # Coverage of the sphere by standard triangles at arbitrary rank -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The explicit standard triangles cover the sphere for every puncture count at least two. -/
theorem peripheral_standard_triangle_cover (n : ℕ) (z : OnePoint ℂ) :
    ∃ (τ : hg2_Tri Unit (n + 2)) (a : StdSimplex ℝ (Fin 3)),
      peripheralStandardTriangle n τ a = z := by
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨Sum.inl (⟨n + 1, by omega⟩, ()), StdSimplex.single 1, ?_⟩
    simp [peripheralStandardTriangle, peripheralStandardCone, hg5_coneFun, hg5_chartInv_zero]
  | coe w =>
    rcases le_or_gt 1 (peripheralFanSize (((n : ℝ) + 1) / 2) w) with hN | hN
    · rcases le_or_gt 0 (w.re + 11 / 2) with hX | hX
      · obtain ⟨a, ha⟩ := peripheral_cone_hits (((n : ℝ) + 1) / 2) ((n : ℝ) + 1)
          (by positivity) (by positivity)
          (by rw [abs_of_pos (by positivity)]; ring) w hN
          (mul_nonneg hX (by positivity))
        refine ⟨Sum.inl (⟨n + 1, by omega⟩, ()), a, ?_⟩
        simpa only [peripheralStandardTriangle, lt_self_iff_false, dite_false] using ha
      · obtain ⟨a, ha⟩ := peripheral_cone_hits (((n : ℝ) + 1) / 2) (-((n : ℝ) + 1))
          (by positivity) (neg_ne_zero.mpr (by positivity))
          (by rw [abs_neg, abs_of_pos (by positivity)]; ring) w hN
          (mul_nonneg_of_nonpos_of_nonpos hX.le (neg_nonpos.mpr (by positivity)))
        refine ⟨Sum.inr (⟨n + 1, by omega⟩, ()), a, ?_⟩
        simpa only [peripheralStandardTriangle, lt_self_iff_false, dite_false] using ha
    · obtain ⟨hy, hr⟩ := peripheral_fan_profile_bound _ (by positivity) w hN
      obtain ⟨i, hi, hlo, hhi⟩ := peripheral_standard_find_interval n (hg5_rho w) hr
      obtain ⟨hp, hp'⟩ := peripheral_standard_profile_order n i hi
      rcases le_or_gt (hg5_rho w) (peripheralStandardMark n ⟨i.val, hi⟩) with hm | hm
      · obtain ⟨a, ha⟩ := hg5_wedge_hits _ _ hp.ne w hy
          (div_nonneg (by linarith) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith))
        refine ⟨Sum.inl (i, ()), a, ?_⟩
        simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ha]
      · obtain ⟨a, ha⟩ := hg5_wedge_hits _ _ hp'.ne' w hy
          (div_nonneg_of_nonpos (by linarith) (by linarith))
          ((div_le_one_of_neg (by linarith)).mpr (by linarith))
        refine ⟨Sum.inr (i, ()), a, ?_⟩
        simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ha]

#print axioms peripheral_standard_triangle_cover
end HodgeLean.Foundations.Program.G34Native
