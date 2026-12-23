module

public import HodgeLean.Foundations.Library.QuadraticForms.PadicQuaternaryIsotropyProofs

/-! # Quaternary isotropy over p-adic fields

The implication from a nonsquare discriminant gives a nonzero isotropic vector in dimension four.
This supplies the local step for representing a value by a pure quaternion norm.
-/

public section

namespace HodgeLean.Foundations.Library.QuadraticForms

/-- A quaternary quadratic form over a p-adic field is isotropic if its discriminant is nonsquare.
The nonsquare premise also forces nondegeneracy, since zero is a square.
Source: Serre, A Course in Arithmetic, 1973, Chapter IV, §2.2, Theorem 6(iii).
The downstream use is the embedding criterion in Voight, Quaternion Algebras v1.0.7u,
Proposition 14.6.7. -/
theorem padic_quaternary_isotropic_of_nonsquare_disc
    (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (q : QuadraticForm ℚ_[p] V) (basis : Module.Basis (Fin 4) ℚ_[p] V)
    (hdisc : ¬ IsSquare (q.discr basis)) :
    ∃ v : V, v ≠ 0 ∧ q v = 0 :=
  PadicQuaternaryIsotropyProofs.padic_quaternary_isotropic_of_nonsquare_disc_aux p q basis hdisc

#print axioms padic_quaternary_isotropic_of_nonsquare_disc

end HodgeLean.Foundations.Library.QuadraticForms
