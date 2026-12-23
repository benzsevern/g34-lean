module

public import HodgeLean.Foundations.Library.Quaternion.GlobalQuadraticEmbeddingProofs

/-! # Quadratic embeddings and ramification over ℚ

The implication from local nonsplitting at the ramified places gives a quadratic
subfield of a presented rational quaternion algebra. The converse recovers the
local restrictions from the embedding. This supplies the arithmetic input for
the quaternion presentation used in G34 Corollary `cor:typeIII`.
-/

public section

open scoped Quaternion
open HodgeLean.Foundations.MeyerRational (binaryNormSymbol)

namespace HodgeLean.Foundations.Library.Quaternion

/-- A quadratic field `ℚ(√d)` embeds in `(a, b)` exactly when `d` remains a nonsquare
at every place with Hilbert symbol `−1`. The rational nonsquare hypothesis makes
the source of each algebra homomorphism a field.
Source: Voight, Quaternion Algebras v1.0.7u, Proposition 14.6.7 (iii) and (v)
(checked against source). -/
theorem quaternion_embeds_quadratic_iff {a b d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : ¬ IsSquare d) :
    Nonempty (QuadraticAlgebra ℚ d 0 →ₐ[ℚ] ℍ[ℚ, a, 0, b]) ↔
      (binaryNormSymbol ℝ (a : ℝ) (b : ℝ) = -1 → ¬ IsSquare (d : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) = -1 → ¬ IsSquare (d : ℚ_[p])) :=
  GlobalQuadraticEmbeddingProofs.quaternion_embeds_quadratic_iff_aux ha hb hd

#print axioms quaternion_embeds_quadratic_iff

end HodgeLean.Foundations.Library.Quaternion
