module

public import Mathlib.Data.Set.Function

@[expose] public section

/-! # Appending a regular point to a labelled configuration -/
namespace HodgeLean.Foundations.Program.G34Native

/-- A point outside the marked range can be appended as an additional label. -/
theorem peripheral_regular_option_injective {ι X : Type} (a : ι → X)
    (ha : Function.Injective a) (x : X) (hx : x ∉ Set.range a) :
    Function.Injective (fun i : Option ι => i.elim x a) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change x = a j at hij
      exact False.elim (hx ⟨j, hij.symm⟩)
  | some i =>
    cases j with
    | none =>
      change a i = x at hij
      exact False.elim (hx ⟨i, hij⟩)
    | some j =>
      change a i = a j at hij
      exact congrArg some (ha hij)

#print axioms peripheral_regular_option_injective
end HodgeLean.Foundations.Program.G34Native
