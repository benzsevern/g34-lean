module

public import HodgeLean.Foundations.Library.Hilbert.IdealCech
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # Homogeneous equation spaces and saturated ideals

Checked: shared data, separated from the uniform-regularity consumer so that
hyperplane induction can use them without an import cycle.
-/
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- The vector space of degree-d equations of a homogeneous ideal.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §2. -/
def equationSpace (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
  (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype

/-- Checked: each graded coordinate quotient is finite dimensional.
Source: Nitsure, §2; MvPolynomial.homogeneousSubmodule_fg. -/
theorem degree_quotient_finite (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    Module.Finite ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸ equationSpace n I d) := by
  haveI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) d)
  infer_instance

/-- The Hilbert function of the graded coordinate ring, using its actual degree quotient.
Source: Nitsure, §2 (Hilbert polynomial and regularity). -/
def quotientHilbertFunction (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) : ℕ :=
  Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸ equationSpace n I d)

/-- Data for a saturated homogeneous ideal. Saturation uses all forms of a common degree,
which generate the corresponding power of the irrelevant ideal.
Source: Nitsure, §2; Hartshorne, Algebraic Geometry, II.5. -/
structure SaturatedIdeal (n : ℕ) where
  ideal : Ideal (MvPolynomial (Fin (n + 1)) ℂ)
  homogeneous : ideal.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)
  saturated : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
    b.1 * a ∈ ideal) → a ∈ ideal

end HodgeLean.Foundations.Library.Hilbert
