module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeSphereTuple
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section

/-! # Distinguishing the retained free generator conjugacy classes -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Distinct free generators have distinct conjugacy classes, detected by the
exponent of one retained generator in a commutative target. -/
theorem peripheral_free_generators_isConj_iff {α : Type} [DecidableEq α] (a b : α) :
    IsConj (FreeGroup.of a) (FreeGroup.of b) ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    let f : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift
      (fun k => Multiplicative.ofAdd (if k = a then (1 : ℤ) else 0))
    have he : f (FreeGroup.of a) = f (FreeGroup.of b) :=
      isConj_iff_eq.mp (f.map_isConj h)
    have hi := congrArg Multiplicative.toAdd he
    simp only [f, FreeGroup.lift_apply_of, ite_true, Ne.symm hab, ite_false] at hi
    change (1 : ℤ) = 0 at hi
    omega
  · rintro rfl
    exact IsConj.refl _

end HodgeLean.Foundations.Program.G34Native
