module

public import HodgeLean.Foundations.Library.Hilbert.AmpleFibreEulerProofs

/-! # Euler polynomial for the original fibre twists

Implication from properness, an invertible sheaf and a dimension bound to a
single Euler polynomial for its tensor powers. The section comparison for high
twists and the comparison after field extension are separate steps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert

/-- One polynomial in the original exponent gives the Euler values of all the tensor powers.
Source: Fermat's Last Theorem Lean project (2026), theorem
`OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq_monoidalV2` at commit 6e837e75
(checked against the port). -/
theorem ampleFibreEulerPolynomial {k : Type} [Field k] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (.of k)) [IsProper p] (K : Z.OrderedAffineCover)
    (L : Z.Modules) (hL : L.IsInvertible)
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules p (L.tensorPow m)).eulerChar K : ℚ) =
        P.eval (m : ℚ) :=
  AmpleFibreEulerProofs.ampleFibreEulerPolynomial_aux p K L hL d hd

#print axioms ampleFibreEulerPolynomial

end HodgeLean.Foundations.Library.Hilbert
