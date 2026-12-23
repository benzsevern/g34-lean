module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannBridgeDefs
import HodgeLean.Foundations.Library.Hilbert.MacaulayMonomialSteps

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Macaulay’s upper bound for the next degree, written using an admissible Gotzmann expansion.
Source: M. Green, Restrictions of linear series to hyperplanes, and some results of Macaulay
and Gotzmann, LNM 1389 (1989), 76–86 (Macaulay growth). -/
theorem quotientHilbertFunction_le_succ_of_gotzmann_expansion_aux (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d) :
    quotientHilbertFunction n J (d + 1) ≤ gotzmannExpansionValue a (d + 1) := by
  obtain ⟨B, C, hBd, hCd, hB, hC, hpred⟩ := exists_standardMonomialFamilies_adjacent J d
  change B.card = quotientHilbertFunction n J d at hBd
  change C.card = quotientHilbertFunction n J (d + 1) at hCd
  rw [← hCd]
  exact card_succ_le_gotzmann_of_predecessors d s a ha hs hd B C hB hC hpred
    (hBd.trans hstart)

#print axioms quotientHilbertFunction_le_succ_of_gotzmann_expansion_aux

end HodgeLean.Foundations.Library.Hilbert
