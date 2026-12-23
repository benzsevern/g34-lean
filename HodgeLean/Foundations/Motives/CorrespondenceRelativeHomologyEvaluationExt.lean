module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Detection of actual relative homology by actual cohomology evaluation
-/
noncomputable section
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives

/-- Actual relative cohomology evaluations distinguish actual rational
relative homology classes, without a finite-dimensionality premise.
Source: Hatcher, Algebraic Topology, §3.1, universal coefficients over a field. -/
theorem relative_homology_eq_of_evaluations_eq (P : TopPair.{0}) (n : ℕ)
    (a b : RelativeHomology ℚ P n)
    (h : ∀ β : RelativeCohomology ℚ P n,
      relativeCohomologyEquivDualHomology ℚ P n β a =
        relativeCohomologyEquivDualHomology ℚ P n β b) : a = b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  obtain ⟨β, rfl⟩ := (relativeCohomologyEquivDualHomology ℚ P n).surjective l
  rw [map_sub, h β, sub_self]

#print axioms relative_homology_eq_of_evaluations_eq
end HodgeLean.Foundations.Motives
