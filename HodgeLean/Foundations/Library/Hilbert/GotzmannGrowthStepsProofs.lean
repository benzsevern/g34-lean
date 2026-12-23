module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannMacaulayProofs
public import HodgeLean.Foundations.Library.Hilbert.GotzmannMonomialReduction

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Gotzmann’s persistence step from degrees `d` and `d + 1` to degree `d + 2`.
Source: G. Gotzmann, Eine Bedingung für die Flachheit und das Hilbertpolynom eines
graduierten Ringes, Math. Z. 158 (1978), 61–70. -/
theorem quotientHilbertFunction_succ_succ_of_maximal_growth_aux (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    quotientHilbertFunction n J (d + 2) = gotzmannExpansionValue a (d + 2) := by
  refine le_antisymm ?_ ?_
  · exact quotientHilbertFunction_le_succ_of_gotzmann_expansion_aux n (d + 1) s a ha
      (Nat.le_trans hs (Nat.le_succ d)) (Nat.zero_lt_succ d) J hhom hnext
  · obtain ⟨M, hMhom, hMgen, hMmon, hM⟩ :=
      exists_monomial_model_of_gotzmann_growth n d s a ha hs hd J hhom hgen hstart hnext
    rw [← hM (d + 2)]
    exact gotzmann_monomial_growth_lower_bound n d s a ha hs hd M hMhom hMgen hMmon
      ((hM d).trans hstart) ((hM (d + 1)).trans hnext)

#print axioms quotientHilbertFunction_succ_succ_of_maximal_growth_aux

end HodgeLean.Foundations.Library.Hilbert
