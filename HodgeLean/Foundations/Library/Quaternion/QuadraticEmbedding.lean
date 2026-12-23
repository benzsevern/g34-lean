module

public import HodgeLean.Foundations.Library.Quaternion.QuadraticEmbeddingProofs

/-! # Quadratic subfields of a rational quaternion algebra

For a nonsquare rational `d`, the quadratic field `ℚ(√d)` embeds in the quaternion algebra
`(a, b)` over ℚ exactly when the reduced norm on trace-zero quaternions represents `−d`.
On `x i + y j + z ij` that form is `−a x² − b y² + a b z²`.
The local representation statements and the criterion at ramified places belong to
subsequent units.
-/

public section

open scoped Quaternion

namespace HodgeLean.Foundations.Library.Quaternion

/-- The quadratic field `ℚ(√d)` embeds in `(a, b)` over ℚ if and only if the reduced norm form
on pure quaternions represents `−d`. The source of an algebra homomorphism is a field because
`d` is not a square, so every such homomorphism is injective.
Source: Voight, Quaternion Algebras v1.0.7u, Lemma 5.5.4, with the form displayed in §5.5
before Corollary 5.5.2; it is a step of Proposition 14.6.7, cited in Weil classes on
abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, Corollary `cor:typeIII`. -/
theorem quadratic_embeds_iff_pure_norm_represents {a b d : ℚ} (hd : ¬ IsSquare d) :
    Nonempty (QuadraticAlgebra ℚ d 0 →ₐ[ℚ] ℍ[ℚ, a, 0, b]) ↔
      ∃ x y z : ℚ, -a * x ^ 2 + -b * y ^ 2 + a * b * z ^ 2 = -d :=
  QuadraticEmbeddingProofs.quadratic_embeds_iff_pure_norm_represents_aux hd

#print axioms quadratic_embeds_iff_pure_norm_represents

end HodgeLean.Foundations.Library.Quaternion
