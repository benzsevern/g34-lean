module

public import HodgeLean.Foundations.Library.LinearAlgebra.OrthogonalTensorCommutantProofs

public section

/-! # Commutants of orthogonal actions on a tensor factor

The statements give scalar and tensor-factor commutants from the skew-adjoint
equations for a symmetric nondegenerate complex form. The passage to rational
endomorphisms of a type III abelian variety belongs to the consumer.
-/

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.LinearAlgebra

/-- An endomorphism commuting with every skew-adjoint endomorphism for a symmetric
nondegenerate form in complex dimension at least three is scalar.
Source: G34, Hexagon v1.5, § Abelian sixfolds of type III, Corollary `cor:typeIII`,
TeX lines 639–640. Abdulali, Internat. J. Math. 10 (1999), §4, p. 673. -/
theorem orthogonal_commutant_scalar {n : ℕ} (hn : 3 ≤ n)
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (X : Module.End ℂ (Fin n → ℂ))
    (hX : ∀ T : Module.End ℂ (Fin n → ℂ),
      (∀ u v, B (T u) v + B u (T v) = 0) → X * T = T * X) :
    ∃ c : ℂ, X = c • LinearMap.id :=
  orthogonal_commutant_scalar_aux hn B hSymm hNondeg X hX

/-- An endomorphism commuting with the right-factor orthogonal Lie algebra acts
by a unique endomorphism of the left factor tensored with the identity.
Source: G34, Hexagon v1.5, § Abelian sixfolds of type III, Corollary `cor:typeIII`,
TeX lines 639–640. Abdulali, Internat. J. Math. 10 (1999), §4, p. 673. -/
theorem orthogonal_lTensor_commutant {n : ℕ} (hn : 3 ≤ n)
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (Y : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)))
    (hY : ∀ T : Module.End ℂ (Fin n → ℂ),
      (∀ u v, B (T u) v + B u (T v) = 0) →
      Y * T.lTensor (Fin 2 → ℂ) = T.lTensor (Fin 2 → ℂ) * Y) :
    ∃! M : Module.End ℂ (Fin 2 → ℂ), Y = M.rTensor (Fin n → ℂ) :=
  orthogonal_lTensor_commutant_aux hn B hSymm hNondeg Y hY

#print axioms orthogonal_commutant_scalar
#print axioms orthogonal_lTensor_commutant

end HodgeLean.Foundations.Library.LinearAlgebra
