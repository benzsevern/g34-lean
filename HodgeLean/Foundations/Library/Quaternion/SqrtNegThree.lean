module

public import HodgeLean.Foundations.Library.Quaternion.SqrtNegThreeProofs

/-! # A quaternion presentation at a chosen square root of −3

The implication from a square root of −3 in a rational quaternion algebra gives a presentation
with that root as the first generator. For a definite input the second parameter is negative.
The embedding criterion at ramified places and the PEL conditions belong to subsequent units.
-/

public section

open scoped Quaternion

namespace HodgeLean.Foundations.Library.Quaternion

/-- A rational quaternion with square −3 extends to standard generators, with a negative
second parameter when the original presentation is definite.
Source: Voight, Quaternion Algebras v1.0.7u, Main Theorem 4.4.1 and §14.1; Weil classes on
abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, Corollary `cor:typeIII`. -/
theorem quaternion_presentation_of_sqrt_neg_three {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ℍ[ℚ, a, 0, b])
    (hx : x * x = algebraMap ℚ ℍ[ℚ, a, 0, b] (-3)) :
    ∃ c : ℚ, c ≠ 0 ∧ (a < 0 → b < 0 → c < 0) ∧
      ∃ e : ℍ[ℚ, -3, 0, c] ≃ₐ[ℚ] ℍ[ℚ, a, 0, b],
        e ⟨0, 1, 0, 0⟩ = x :=
  SqrtNegThreeProofs.quaternion_presentation_of_sqrt_neg_three_aux ha hb x hx

#print axioms quaternion_presentation_of_sqrt_neg_three

end HodgeLean.Foundations.Library.Quaternion
