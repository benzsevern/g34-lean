module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningGradedSteps

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-zero localization modulo the contraction of the localized ideal.
Source: Stacks Project (2026), Tag 01M3, §27.8 (checked against source). -/
abbrev gradedChartQuotient (n : ℕ) {A : Type} [CommRing A]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (i : Fin (n + 1)) :=
  let H := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
  let P := Submonoid.powers (MvPolynomial.X (R := A) i)
  let L := HomogeneousLocalization H P
  L ⧸ Ideal.comap (algebraMap L (Localization P))
    (Ideal.map (algebraMap (MvPolynomial (Fin (n + 1)) A) (Localization P)) I)

/-- Coefficients map to constant fractions in the chart quotient.
Source: Stacks Project (2026), Tag 01M3, §27.8 (checked against source). -/
def gradedChartMap (n : ℕ) {A : Type} [CommRing A]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (i : Fin (n + 1)) :
    A →+* gradedChartQuotient n I i :=
  (Ideal.Quotient.mk _).comp
    ((HomogeneousLocalization.fromZeroRingHom _ _).comp (ProjSpace.grad0Equiv A n).toRingHom)

#print axioms gradedChartQuotient
#print axioms gradedChartMap

end ProjectiveFlatteningGradedSteps

end HodgeLean.Foundations.Library.Hilbert
