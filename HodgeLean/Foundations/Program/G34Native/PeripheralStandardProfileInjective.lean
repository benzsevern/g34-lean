module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangles

@[expose] public section

/-! # Recovery of indices from standard real profiles -/

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A finite mark profile determines its index. -/
theorem peripheral_standard_mark_injective (n : ℕ) :
    Function.Injective (peripheralStandardMark n) := by
  intro i j h
  apply Fin.ext
  have he : (i.val : ℝ) = j.val := by
    dsimp [peripheralStandardMark] at h
    linarith
  exact_mod_cast he

/-- An arc profile determines its index. -/
theorem peripheral_standard_waist_injective (n : ℕ) :
    Function.Injective (peripheralStandardWaist n) := by
  intro i j h
  apply Fin.ext
  have he : (i.val : ℝ) = j.val := by
    dsimp [peripheralStandardWaist] at h
    linarith
  exact_mod_cast he

#print axioms peripheral_standard_mark_injective
#print axioms peripheral_standard_waist_injective
end HodgeLean.Foundations.Program.G34Native
