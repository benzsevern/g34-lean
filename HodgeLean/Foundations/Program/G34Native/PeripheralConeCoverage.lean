module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConeGeometry
public import HodgeLean.Foundations.Program.G34Native.PeripheralFanSize

@[expose] public section

/-! # Coverage by an outer cone of arbitrary signed width -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A cone covers the exterior of the finite fan on its signed side. -/
theorem peripheral_cone_hits (R k : ℝ) (hR : 0 < R) (hk : k ≠ 0)
    (hkR : |k| = 2 * R) (w : ℂ) (hN : 1 ≤ peripheralFanSize R w)
    (hsg : 0 ≤ (w.re + 11 / 2) * k) :
    ∃ a : StdSimplex ℝ (Fin 3), peripheralStandardCone k hk a = (w : OnePoint ℂ) := by
  set N := peripheralFanSize R w with hNdef
  have hN0 : 0 < N := by linarith
  set S := 1 / N with hS
  have hS0 : 0 < S := by rw [hS]; positivity
  have hS1 : S ≤ 1 := by rw [hS, div_le_one hN0]; exact hN
  have hSN : S * N = 1 := by rw [hS]; field_simp
  set d := w.im * S ^ 2 / 10 with hd
  have hNd : |w.im| / 10 ≤ N := by
    rw [hNdef, peripheralFanSize]
    exact le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hR.le)
  have hdS : |d| ≤ S := by
    rw [hd, abs_div, abs_mul, abs_of_pos (pow_pos hS0 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hbound : |w.im| / 10 * S ≤ 1 := by
      calc |w.im| / 10 * S ≤ N * S := by nlinarith
           _ = 1 := by rw [mul_comm]; exact hSN
    nlinarith
  have hdS' := abs_le.mp hdS
  set a := hg5_pt ((S + d) / 2) (1 - S) ((S - d) / 2)
    (by linarith) (by linarith) (by linarith) (by ring) with ha
  have haS : a.weights 0 + a.weights 2 = S := by simp [ha]; ring
  obtain ⟨w', hw', hre, him⟩ := peripheral_cone_coordinates k hk a (by rw [haS]; exact hS0)
  refine ⟨a, ?_⟩
  rw [hw']
  congr 1
  rw [haS] at hre him
  have hm : min (a.weights 0) (a.weights 2) = (S - |d|) / 2 := by
    simp only [ha, hg5_pt_w0, hg5_pt_w2]
    exact hg5_min_half S d
  rw [hm] at hre
  have hS2 : S ^ 2 ≠ 0 := (pow_pos hS0 2).ne'
  apply Complex.ext
  · have hX : S - |d| = S ^ 2 * |w.re + 11 / 2| / R := by
      have he : |d| = S ^ 2 * |w.im| / 10 := by
        rw [hd, abs_div, abs_mul, abs_of_pos (pow_pos hS0 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        ring
      rw [he]
      have hnorm : S * (|w.re + 11 / 2| / R + |w.im| / 10) = 1 := by
        rw [← peripheralFanSize, ← hNdef]
        exact hSN
      have heq : 1 - S * (|w.im| / 10) = S * (|w.re + 11 / 2| / R) := by
        nlinarith only [hnorm]
      calc
        S - S ^ 2 * |w.im| / 10 = S * (1 - S * (|w.im| / 10)) := by ring
        _ = S * (S * (|w.re + 11 / 2| / R)) := by rw [heq]
        _ = S ^ 2 * |w.re + 11 / 2| / R := by ring
    rw [hX] at hre
    have hre' : w'.re + 11 / 2 = k * |w.re + 11 / 2| / (2 * R) := by
      rw [hre]
      field_simp
    have hsgn : k * |w.re + 11 / 2| = 2 * R * (w.re + 11 / 2) := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg hk0] at hkR
        have hX0 : 0 ≤ w.re + 11 / 2 := by
          by_contra hc
          push Not at hc
          nlinarith
        rw [abs_of_nonneg hX0, hkR]
      · rw [abs_of_neg hk0] at hkR
        have hX0 : w.re + 11 / 2 ≤ 0 := by
          by_contra hc
          push Not at hc
          nlinarith
        rw [abs_of_nonpos hX0]
        nlinarith
    rw [hsgn] at hre'
    have he : 2 * R * (w.re + 11 / 2) / (2 * R) = w.re + 11 / 2 := by
      field_simp
    rw [he] at hre'
    linarith
  · have he : a.weights 0 - a.weights 2 = d := by simp [ha]; ring
    rw [him, he, hd]
    field_simp

#print axioms peripheral_cone_hits
end HodgeLean.Foundations.Program.G34Native
