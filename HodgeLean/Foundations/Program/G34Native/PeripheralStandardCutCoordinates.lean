module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCutBounds

@[expose] public section

/-! # Literal slit coordinates and the selected finite cut endpoints -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- All affine punctures lie on the real axis. -/
theorem peripheral_standard_affine_mark_im (n : ℕ) (i : Fin (n + 1)) :
    (peripheralStandardAffineMark n i).im = 0 := by simp [peripheralStandardAffineMark]

/-- Real coordinates retain every affine puncture label. -/
theorem peripheral_standard_affine_re_injective (n : ℕ) :
    Function.Injective (fun i => (peripheralStandardAffineMark n i).re) := by
  intro i j hij
  apply Fin.ext
  have hv : (i.val : ℝ) = j.val := by
    simp only [peripheralStandardAffineMark, Complex.neg_re, Complex.ofReal_re,
      peripheralStandardMark] at hij
    linarith
  exact_mod_cast hv

/-- A strip of width three quarters isolates one affine puncture. -/
theorem peripheral_standard_affine_strip_isolates (n : ℕ) (i : Fin (n + 1))
    (b : ℂ) (hb : b ∈ Set.range (peripheralStandardAffineMark n))
    (hd : |b.re - (peripheralStandardAffineMark n i).re| < 3 / 4) :
    b = peripheralStandardAffineMark n i := by
  obtain ⟨j, rfl⟩ := hb
  apply congrArg (peripheralStandardAffineMark n)
  apply Fin.ext
  simp only [peripheralStandardAffineMark, Complex.neg_re, Complex.ofReal_re,
    peripheralStandardMark] at hd
  have hd' := abs_lt.mp hd
  rcases lt_trichotomy j.val i.val with h | h | h
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith
  · exact h
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith

/-- The two selected endpoints straddle exactly the indexed affine puncture and lie
in its positive upper strip. The original arc has the right endpoint first. -/
theorem peripheral_standard_cut_endpoints (n : ℕ) (i : Fin (n + 1)) :
    0 < (peripheralStandardAffinePath n i.castSucc (peripheralStandardCutTime n) : ℂ).im ∧
    0 < (peripheralStandardAffinePath n i.succ (peripheralStandardCutTime n) : ℂ).im ∧
    0 < (peripheralStandardAffinePath n i.castSucc (peripheralStandardCutTime n) : ℂ).re -
      (peripheralStandardAffineMark n i).re ∧
    (peripheralStandardAffinePath n i.castSucc (peripheralStandardCutTime n) : ℂ).re -
      (peripheralStandardAffineMark n i).re < 3 / 4 ∧
    -(3 / 4) < (peripheralStandardAffinePath n i.succ (peripheralStandardCutTime n) : ℂ).re -
      (peripheralStandardAffineMark n i).re ∧
    (peripheralStandardAffinePath n i.succ (peripheralStandardCutTime n) : ℂ).re -
      (peripheralStandardAffineMark n i).re < 0 := by
  have ht := peripheral_standard_cut_time_half n
  have hr := abs_lt.mp (peripheral_standard_cut_waist_distance n i.castSucc
    (peripheralStandardCutTime n) ht.le le_rfl)
  have hl := abs_lt.mp (peripheral_standard_cut_waist_distance n i.succ
    (peripheralStandardCutTime n) ht.le le_rfl)
  simp only [peripheralStandardAffineMark, Complex.neg_re, Complex.ofReal_re,
    peripheralStandardMark, peripheralStandardWaist, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one] at hr hl ⊢
  rw [peripheral_standard_affine_path_im, peripheral_standard_affine_path_im]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms peripheral_standard_affine_mark_im
#print axioms peripheral_standard_affine_re_injective
#print axioms peripheral_standard_affine_strip_isolates
#print axioms peripheral_standard_cut_endpoints
end HodgeLean.Foundations.Program.G34Native
