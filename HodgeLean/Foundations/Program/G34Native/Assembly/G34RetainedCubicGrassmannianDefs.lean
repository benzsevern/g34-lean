module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDefs
public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "Forms[" n "," d "]" => homogeneousSubmodule (Fin (n + 1)) ℂ d

/-- The degree basis in the pivot and complementary order of A2.
Source: Mathlib v4.36.0, Lemma `MvPolynomial.homogeneousSubmodule_eq_finsupp_supported`. -/
def retainedDegreeMonomialBasis {N d k s : ℕ}
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d) :
    Module.Basis (Fin k ⊕ Fin s) ℂ Forms[N,d] where
  repr := (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin (N + 1)) ℂ d))
    ≪≫ₗ AddMonoidAlgebra.supportedEquivFinsupp _ ≪≫ₗ Finsupp.domLCongr order.symm

/-- The normalized degree quotient on the homogeneous forms, with coefficients in `R`. -/
def retainedDegreeProjection {N d k s : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d) (B : Fin s → Fin k → R) :
    Forms[N,d] →ₗ[ℂ] (Fin k → R) :=
  (retainedDegreeMonomialBasis order).constr ℂ (Sum.elim (fun l ↦ Pi.single l 1) B)

example {N d k s : ℕ} (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d)
    (B : Fin s → Fin k → ℂ) (j : Fin s) :
    retainedDegreeProjection order B (retainedDegreeMonomialBasis order (Sum.inr j)) = B j :=
  (retainedDegreeMonomialBasis order).constr_basis ℂ _ _

/-- The same row map in the source coordinates used by the projective degree Grassmannian. Source:
Mathlib v4.36.0, Definition `AlgebraicGeometry.Scheme.ΓSpecIso`. -/
def retainedDegreeQuotientMatrix {N d k s : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d) (B : Fin s → Fin k → R) :
    Matrix (Fin k) (Fin (projectiveDegreeRank N d)) Γ((coefficientSpec R).left, ⊤) :=
  fun l j ↦ (Scheme.ΓSpecIso (CommRingCat.of R)).inv
    (retainedDegreeProjection order B ((degreeCoordinates N d).symm (Pi.single j 1)) l)

#print axioms retainedDegreeMonomialBasis
#print axioms retainedDegreeProjection
#print axioms retainedDegreeQuotientMatrix

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
