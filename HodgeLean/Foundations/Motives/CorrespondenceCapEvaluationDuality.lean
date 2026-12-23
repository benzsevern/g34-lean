module

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Evaluation of a homology-valued map against its full dual
-/
noncomputable section
namespace HodgeLean.Foundations.Motives

/-- For finite-dimensional homology, unique representation of every functional
by cap evaluation is equivalent to bijectivity of the actual cap map. -/
theorem bijective_iff_unique_dual_evaluation
    {K V H C : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    [AddCommGroup C] [Module K C] [FiniteDimensional K H]
    (E : C ≃ₗ[K] Module.Dual K H) (f : V →ₗ[K] H) :
    Function.Bijective f ↔
      ∀ l : Module.Dual K C, ∃! v : V, ∀ c : C, E c (f v) = l c := by
  let D : H ≃ₗ[K] Module.Dual K C := (Module.evalEquiv K H).trans E.dualMap
  have he (v : V) (l : Module.Dual K C) :
      D (f v) = l ↔ ∀ c : C, E c (f v) = l c := by
    constructor
    · intro h c
      exact LinearMap.congr_fun h c
    · intro h
      exact LinearMap.ext h
  constructor
  · intro hf l
    obtain ⟨v, hv, hu⟩ := (D.bijective.comp hf).existsUnique l
    exact ⟨v, (he v l).mp hv, fun x hx => hu x ((he x l).mpr hx)⟩
  · intro h
    have hg : Function.Bijective (fun v => D (f v)) := by
      apply (Function.bijective_iff_existsUnique _).mpr
      intro l
      obtain ⟨v, hv, hu⟩ := h l
      exact ⟨v, (he v l).mpr hv, fun x hx => hu x ((he x l).mp hx)⟩
    constructor
    · intro a b hab
      exact hg.injective (congrArg D hab)
    · intro x
      obtain ⟨v, hv⟩ := hg.surjective (D x)
      exact ⟨v, D.injective hv⟩

#print axioms bijective_iff_unique_dual_evaluation
end HodgeLean.Foundations.Motives
