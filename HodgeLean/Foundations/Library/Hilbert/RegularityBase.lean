module

public import HodgeLean.Foundations.Library.Hilbert.SaturatedPoint
public import HodgeLean.Foundations.Library.Hilbert.GenericHyperplane
public import HodgeLean.Foundations.Library.Hilbert.PolynomialValues

@[expose] public section

/-! # The zero-dimensional ambient base of uniform regularity

Checked: homogeneous polynomials in one variable have a single monomial in each degree.
This is the ambient projective-dimension-zero case of the induction, not a parameter scheme.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the only saturated homogeneous ideals in one variable are zero and
one, corresponding to the whole projective point and its empty subscheme.
Source: Nitsure, §2, the n = 0 base of the regularity induction. -/
theorem saturatedIdeal_zero_dim (I : SaturatedIdeal 0) :
    I.ideal = ⊥ ∨ I.ideal = ⊤ := by
  exact saturated_one_variable_eq_bot_or_top I.ideal I.homogeneous I.saturated

/-- Checked: the coordinate Hilbert function of the projective point is one.
Source: Nitsure, §2, the projective-dimension-zero base case. -/
theorem zero_dim_hilbertFunction_bot (d : ℕ) :
    quotientHilbertFunction 0 ⊥ d = 1 := by
  have : Module.Finite ℂ (homogeneousSubmodule (Fin 1) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin 1) (R := ℂ) d)
  unfold quotientHilbertFunction
  rw [equationSpace_bot]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule ℂ (homogeneousSubmodule (Fin 1) ℂ d))
  rw [finrank_bot, Nat.add_zero] at h
  rw [h, one_variable_degree_span]
  exact finrank_span_singleton (pow_ne_zero d (X_ne_zero (0 : Fin 1)))

/-- Checked: the empty subscheme has zero coordinate Hilbert function.
Source: Nitsure, §2; the definition of quotientHilbertFunction. -/
theorem quotientHilbertFunction_top (n d : ℕ) :
    quotientHilbertFunction n ⊤ d = 0 := by
  unfold quotientHilbertFunction
  rw [equationSpace_top]
  exact Module.finrank_zero_of_subsingleton

/-- Checked: the zero-dimensional ambient case of uniform_generation_aux has
uniform bound zero, for every rational polynomial (including inadmissible ones).
Source: Nitsure, §2, the n = 0 base of Theorem 2.3. -/
theorem uniform_generation_zero (P : Polynomial ℚ) :
    ∀ I : SaturatedIdeal 0,
      (∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction 0 I.ideal d : ℚ) = P.eval (d : ℚ)) →
      I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ 0, a.IsHomogeneous d} ∧
      ∀ d : ℕ, (quotientHilbertFunction 0 I.ideal d : ℚ) = P.eval (d : ℚ) := by
  intro I hP
  have hcases := saturatedIdeal_zero_dim I
  have hg : I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ 0, a.IsHomogeneous d} := by
    refine le_antisymm ?_ ?_
    · rcases hcases with hbot | htop
      · rw [hbot]
        exact bot_le
      · have hone : (1 : MvPolynomial (Fin 1) ℂ) ∈ I.ideal := htop ▸ Submodule.mem_top
        have hs : Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ 0, a.IsHomogeneous d} = ⊤ :=
          (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span
            ⟨hone, 0, le_refl 0, isHomogeneous_one (Fin 1) ℂ⟩)
        rw [hs]
        exact le_top
    · apply Ideal.span_le.mpr
      intro a ha
      exact ha.1
  have hc : ∃ c : ℕ, ∀ d, quotientHilbertFunction 0 I.ideal d = c := by
    rcases hcases with hbot | htop
    · exact ⟨1, fun d => hbot ▸ zero_dim_hilbertFunction_bot d⟩
    · exact ⟨0, fun d => htop ▸ quotientHilbertFunction_top 0 d⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d₀, hd₀⟩ := hP
  have hp : P = Polynomial.C (c : ℚ) :=
    polynomial_eq_of_eventual_nat_eval_eq P (Polynomial.C (c : ℚ)) d₀ (by
      intro d hd
      rw [← hd₀ d hd, hc d, Polynomial.eval_C])
  refine ⟨hg, fun d => ?_⟩
  rw [hc d, hp, Polynomial.eval_C]

#print axioms uniform_generation_zero

#print axioms zero_dim_hilbertFunction_bot
#print axioms quotientHilbertFunction_top

#print axioms saturatedIdeal_zero_dim


end HodgeLean.Foundations.Library.Hilbert
