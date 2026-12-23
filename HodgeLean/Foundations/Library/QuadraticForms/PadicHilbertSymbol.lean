module

public import HodgeLean.Foundations.Library.QuadraticForms.PadicHilbertSymbolProofs

/-! # Nondegeneracy of the p-adic Hilbert symbol

The implication from a nonsquare first argument gives a nonzero second argument with symbol `-1`.
It applies at every rational prime, including two.
-/

public section

namespace HodgeLean.Foundations.Library.QuadraticForms

open HodgeLean.Foundations.MeyerRational

/-- A nonsquare in a p-adic field has a nontrivial Hilbert-symbol pairing.
Source: Voight, Quaternion Algebras v1.0.7u, Lemma 12.4.6 for odd residue characteristic and
Corollary 13.4.6 for the general case, which includes the prime two. -/
theorem binaryNormSymbol_padic_exists_neg_one_of_not_isSquare
    (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (ha : ¬ IsSquare a) :
    ∃ b : ℚ_[p], b ≠ 0 ∧ binaryNormSymbol ℚ_[p] a b = -1 :=
  PadicHilbertSymbolProofs.binaryNormSymbol_padic_exists_neg_one_of_not_isSquare_aux p a ha

#print axioms binaryNormSymbol_padic_exists_neg_one_of_not_isSquare

end HodgeLean.Foundations.Library.QuadraticForms
