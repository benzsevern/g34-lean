module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffinePaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder

@[expose] public section

/-! # Quantitative isolating bounds for the actual standard cuts -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A waist is separated from every finite mark by at least one half. -/
theorem peripheral_standard_waist_mark_gap (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    1 / 2 ≤ |peripheralStandardWaist n i - peripheralStandardMark n j| := by
  rcases lt_or_ge j.val i.val with h | h
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    have hpos : 0 ≤ peripheralStandardWaist n i - peripheralStandardMark n j := by
      dsimp [peripheralStandardWaist, peripheralStandardMark]
      linarith
    rw [abs_of_nonneg hpos]
    dsimp [peripheralStandardWaist, peripheralStandardMark]
    linarith
  · have h' : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    have hneg : peripheralStandardWaist n i - peripheralStandardMark n j ≤ 0 := by
      dsimp [peripheralStandardWaist, peripheralStandardMark]
      linarith
    rw [abs_of_nonpos hneg]
    dsimp [peripheralStandardWaist, peripheralStandardMark]
    linarith

/-- The cut time is just above the real crossings, with a uniform quarter-unit margin. -/
def peripheralStandardCutTime (n : ℕ) : unitInterval :=
  ⟨1 / 2 + 1 / (4 * ((n : ℝ) + 2)), by
    have hpos : 0 < 1 / (4 * ((n : ℝ) + 2)) := by positivity
    have hlt : 1 / (4 * ((n : ℝ) + 2)) < 1 / 2 := by
      apply (div_lt_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 2))).mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    constructor <;> linarith⟩

/-- The cut is above every real mark. -/
theorem peripheral_standard_cut_time_half (n : ℕ) :
    (1 / 2 : ℝ) < peripheralStandardCutTime n := by
  dsimp [peripheralStandardCutTime]
  have hpos : 0 < 1 / (4 * ((n : ℝ) + 2)) := by positivity
  linarith

/-- Between a waist and the selected cut time, each affine arc stays within a quarter
unit of its waist in the horizontal coordinate. -/
theorem peripheral_standard_cut_waist_distance (n : ℕ) (i : Fin (n + 2))
    (t : unitInterval) (ht : (1 / 2 : ℝ) ≤ t) (htu : t ≤ peripheralStandardCutTime n) :
    |(peripheralStandardAffinePath n i t : ℂ).re + peripheralStandardWaist n i| < 1 / 4 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < 4 * ((n : ℝ) + 2) := by positivity
  have hmax : ((n : ℝ) + 1) * (1 / (4 * ((n : ℝ) + 2))) < 1 / 4 := by
    rw [mul_one_div]
    apply (div_lt_iff₀ hd).mpr
    linarith
  have ht' : (t : ℝ) ≤ 1 / 2 + 1 / (4 * ((n : ℝ) + 2)) := htu
  have heq : (peripheralStandardAffinePath n i t : ℂ).re + peripheralStandardWaist n i =
      (peripheralStandardWaist n i + 11 / 2) * (2 * (t : ℝ) - 1) := by
    change 11 / 2 - (peripheralStandardWaist n i + 11 / 2) *
      (1 - |1 - 2 * (t : ℝ)|) + peripheralStandardWaist n i = _
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (t : ℝ) - 1)]
  have hb := mul_le_mul_of_nonneg_right (peripheral_standard_waist_bound n i)
    (by linarith : 0 ≤ 2 * (t : ℝ) - 1)
  have hm := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)
    (show 0 ≤ 1 / 2 + 1 / (4 * ((n : ℝ) + 2)) - (t : ℝ) by linarith)
  nlinarith

/-- The initial affine subarc stays in the downward slit domain. -/
theorem peripheral_standard_cut_initial_slit (n : ℕ) (i : Fin (n + 2))
    (t : unitInterval) (ht : t ≤ peripheralStandardCutTime n) (j : Fin (n + 1))
    (hre : (peripheralStandardAffinePath n i t : ℂ).re = (peripheralStandardAffineMark n j).re) :
    (peripheralStandardAffinePath n i t : ℂ).im < (peripheralStandardAffineMark n j).im := by
  by_contra h
  have him : (peripheralStandardAffineMark n j).im = 0 := by simp [peripheralStandardAffineMark]
  have ht' : (1 / 2 : ℝ) ≤ t := by
    rw [peripheral_standard_affine_path_im, him] at h
    linarith
  have hb := peripheral_standard_cut_waist_distance n i t ht' ht
  rw [hre] at hb
  have hg := peripheral_standard_waist_mark_gap n i j
  simp only [peripheralStandardAffineMark, Complex.neg_re, Complex.ofReal_re] at hb
  have heq : -peripheralStandardMark n j + peripheralStandardWaist n i =
      peripheralStandardWaist n i - peripheralStandardMark n j := by ring
  rw [heq] at hb
  linarith

#print axioms peripheral_standard_waist_mark_gap
#print axioms peripheralStandardCutTime
#print axioms peripheral_standard_cut_time_half
#print axioms peripheral_standard_cut_waist_distance
#print axioms peripheral_standard_cut_initial_slit
end HodgeLean.Foundations.Program.G34Native
