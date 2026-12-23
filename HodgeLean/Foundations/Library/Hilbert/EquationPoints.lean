module

public import HodgeLean.Foundations.Library.Hilbert.BoundedIdeals
public import HodgeLean.Foundations.Library.Hilbert.IndividualBounds
public import Mathlib.RingTheory.Grassmannian

@[expose] public section

/-! # Grassmannian points from actual equation spaces

Checked: a graded quotient of the specified dimension gives a quotient-Grassmannian
point, and equal such points recover bounded saturated ideals.
Open: a uniform degree and the scheme-theoretic closed locus of these points.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Linear coordinates on the entire space of homogeneous degree-m polynomials.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §§2,5. -/
def degreeCoordinates (n m : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ]
      (Fin (Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ m)) → ℂ) := by
  haveI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ m) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) m)
  exact (Module.finBasis ℂ _).equivFun

/-- The actual degree-m equation space as a quotient-Grassmannian point, after a
linear choice of coordinates. Its quotient rank is the quotient Hilbert function.
Source: Nitsure, §5, the Grassmannian assignment in the proof of Theorem 5.1. -/
def equationPoint (n m k N : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ] (Fin N → ℂ))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hk : quotientHilbertFunction n I m = k) :
    Module.Grassmannian ℂ (Fin N → ℂ) k where
  toSubmodule := (equationSpace n I m).map e.toLinearMap
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    have hq := Submodule.Quotient.equiv (equationSpace n I m)
      ((equationSpace n I m).map e.toLinearMap) e rfl
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact hq.finrank_eq.symm.trans hk

/-- Checked: the coordinate kernel is exactly the original homogeneous equation
space transported by e, retaining the actual degree-m polynomial equations.
Source: the definition of equationPoint; Nitsure, §5. -/
theorem equationPoint_submodule (n m k N : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ] (Fin N → ℂ))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hk : quotientHilbertFunction n I m = k) :
    (equationPoint n m k N e I hk : Submodule ℂ (Fin N → ℂ)) =
      (equationSpace n I m).map e.toLinearMap := rfl

/-- Checked: equal quotient-Grassmannian points recover the original bounded
saturated ideals. The assertion compares polynomial ideals, not only supports.
Source: Nitsure, §5, injectivity of the Grassmannian assignment. -/
theorem ideal_eq_of_equationPoint_eq (n m k N : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ] (Fin N → ℂ))
    (I J : SaturatedIdeal n)
    (hI : I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ m, a.IsHomogeneous d})
    (hJ : J.ideal = Ideal.span {a | a ∈ J.ideal ∧ ∃ d ≤ m, a.IsHomogeneous d})
    (hkI : quotientHilbertFunction n I.ideal m = k)
    (hkJ : quotientHilbertFunction n J.ideal m = k)
    (heq : equationPoint n m k N e I.ideal hkI = equationPoint n m k N e J.ideal hkJ) :
    I.ideal = J.ideal := by
  apply ideal_eq_of_equationSpace_eq n m I J hI hJ
  apply Submodule.map_injective_of_injective e.injective
  exact congrArg Module.Grassmannian.toSubmodule heq

#print axioms ideal_eq_of_equationPoint_eq

#print axioms degreeCoordinates
#print axioms equationPoint
#print axioms equationPoint_submodule

end HodgeLean.Foundations.Library.Hilbert
