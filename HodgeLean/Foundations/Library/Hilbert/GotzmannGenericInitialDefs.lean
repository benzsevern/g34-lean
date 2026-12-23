module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannInitialIdeal
public import HodgeLean.Foundations.Program.SchoenTowerI2aLinearCoordinates
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitial

/-- Extend the coefficients of an ideal to a fraction field and apply the matrix
of independent indeterminates.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (generic coordinates). -/
def genericMatrixTransform (n : ℕ)
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    Ideal (MvPolynomial (Fin (n + 1)) K) :=
  let A := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    fun i j => algebraMap A K (X (i, j))
  (J.map (MvPolynomial.map ((algebraMap A K).comp C))).map
    (HodgeLean.Foundations.Program.s2v_i2a_matrixSubstitution K (n + 1) G).toRingHom

example (n : ℕ) (K : Type*) [Field K]
    [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K] :
    genericMatrixTransform n K ⊥ = ⊥ := by
  simp [genericMatrixTransform]

/-- Interpret a finite list of exponent vectors as unit-coefficient monomial generators.
Source: Mathlib, MvPolynomial.mem_ideal_span_monomial_image. -/
def monomialSpan {σ : Type*} (k : Type*) [Field k] (S : Finset (σ →₀ ℕ)) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span ((fun a => monomial a (1 : k)) '' (S : Set (σ →₀ ℕ)))

example {σ : Type*} (k : Type*) [Field k] (a : σ →₀ ℕ) (S : Finset (σ →₀ ℕ))
    (ha : a ∈ S) : monomial a (1 : k) ∈ monomialSpan k S :=
  Ideal.subset_span ⟨a, ha, rfl⟩

end HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitial
