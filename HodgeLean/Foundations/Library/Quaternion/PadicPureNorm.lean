module

public import HodgeLean.Foundations.Library.Quaternion.PadicPureNormProofs

/-! # Pure norm representation at a finite place

The local split condition or local nonsquareness of the quadratic parameter implies
representation by the pure norm form. This supplies the finite-place input to the
quadratic-embedding criterion used in G34, Corollary `cor:typeIII`. -/

public section

open scoped Quaternion TensorProduct

namespace HodgeLean.Foundations.Library.Quaternion

/-- The pure norm form represents `-d` at `p` if the quaternion algebra splits there
or `d` is nonsquare in `ℚ_[p]`.
Source: Voight, Quaternion Algebras (v1.0.7u), Proposition 14.6.7 (iv)–(v) and Lemma 5.5.4
(checked against source). -/
theorem padic_pure_norm_represents (p : ℕ) [Fact p.Prime] (a b d : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hlocal : (∃ q : ℚ_[p] ⊗[ℚ] ℍ[ℚ, a, 0, b], q ≠ 0 ∧ ¬ IsUnit q) ∨
      ¬ IsSquare (d : ℚ_[p])) :
    ∃ x y z : ℚ_[p],
      -(a : ℚ_[p]) * x ^ 2 + -(b : ℚ_[p]) * y ^ 2 + (a : ℚ_[p]) * b * z ^ 2 = -(d : ℚ_[p]) :=
  PadicPureNormProofs.padic_pure_norm_represents_aux p a b d ha hb hlocal

#print axioms padic_pure_norm_represents

end HodgeLean.Foundations.Library.Quaternion
