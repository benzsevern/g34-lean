module
-- shake: keep-all

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

open scoped BigOperators

namespace HodgeLean.Foundations

theorem signed_family_mem_span_of_common_weights_aux
    {I B : Type*} {L : I → Type*} [∀ s, AddCommGroup (L s)]
    (t : Finset B) (weight : B → ℤ) (value : ∀ s, B → L s)
    (target : ∀ s, L s)
    (h : ∀ s, target s = ∑ b ∈ t, weight b • value s b) :
    target ∈ Submodule.span ℤ (Set.range (fun b : t => fun s => value s b)) := by
  have htarget : target = ∑ b ∈ t, weight b • (fun s => value s b) := by
    funext s
    rw [Finset.sum_apply]
    exact h s
  rw [htarget]
  refine Submodule.sum_mem _ ?_
  intro b hb
  exact Submodule.smul_mem _ (weight b) (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)

#print axioms signed_family_mem_span_of_common_weights_aux

end HodgeLean.Foundations
