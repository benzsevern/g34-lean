module

public import HodgeLean.Foundations.Library.Quaternion.LocalSplitProofs

/-! # Finite-place splitting of rational quaternion algebras

For a rational quaternion presentation and a prime, the binary norm symbol detects
whether the scalar extension has a nonzero non-unit. The local criterion supplies
the finite-place input to the quadratic-embedding argument in G34, Corollary `cor:typeIII`. -/

public section

open scoped Quaternion TensorProduct
open HodgeLean.Foundations.MeyerRational (binaryNormSymbol)

namespace HodgeLean.Foundations.Library.Quaternion

/-- A rational quaternion algebra has a nonzero non-unit after scalar extension to `ℚ_[p]`
exactly when its Hilbert symbol at `p` is one.
Source: Voight, Quaternion Algebras (v1.0.7u), Main Theorem 5.4.4 and §12.1 (checked against source). -/
theorem quaternion_local_split_iff_symbol (p : ℕ) [Fact p.Prime] (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ q : ℚ_[p] ⊗[ℚ] ℍ[ℚ, a, 0, b], q ≠ 0 ∧ ¬ IsUnit q) ↔
      binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) = 1 :=
  LocalSplitProofs.quaternion_local_split_iff_symbol_aux p a b ha hb

#print axioms quaternion_local_split_iff_symbol

end HodgeLean.Foundations.Library.Quaternion
