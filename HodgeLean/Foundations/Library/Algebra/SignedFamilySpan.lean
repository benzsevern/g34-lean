module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Algebra.SignedFamilySpanProofs
import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin

/-!
An implication from signed identities with common integer weights gives
membership in the integral supplier span of the family of character lattices.
-/

@[expose] public section

open scoped BigOperators

namespace HodgeLean.Foundations

/-- Common signed coefficients give one span witness across all fibre lattices.
Source: G34 v1.5, Proposition 4.6, step 1 and Theorem 5.1; integral span. -/
theorem signed_family_mem_span_of_common_weights
    {I B : Type*} {L : I → Type*} [∀ s, AddCommGroup (L s)]
    (t : Finset B) (weight : B → ℤ) (value : ∀ s, B → L s)
    (target : ∀ s, L s)
    (h : ∀ s, target s = ∑ b ∈ t, weight b • value s b) :
    target ∈ Submodule.span ℤ (Set.range (fun b : t => fun s => value s b)) :=
  signed_family_mem_span_of_common_weights_aux t weight value target h

-- Evaluate the two coordinates of the target and the signed expansion separately.
example :
    let target : Fin 2 → ℤ := fun s => if s = 0 then -1 else -4
    let weight : Fin 2 → ℤ := fun b => if b = 0 then -2 else 1
    let value : Fin 2 → Fin 2 → ℤ := fun s b =>
      if b = 0 then (s.val : ℤ) + 2 else 3 - (s.val : ℤ)
    (target 0, target 1) = (-1, -4) ∧
    ((∑ b, weight b • value 0 b), (∑ b, weight b • value 1 b)) = (-1, -4) ∧
    (∑ b, (weight b).natAbs • value 0 b) = 7 := by
  decide +kernel

end HodgeLean.Foundations
