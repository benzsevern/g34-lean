module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularCoefficientCoboundary

@[expose] public section

/-! Literal coefficient maps on singular presheaf and sheaf complexes. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The pointwise simplex coefficient map defines a map of actual singular presheaf complexes.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def presheafComplexCoefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    singularCochainPresheafComplex R X ⟶ singularCochainPresheafComplex S X where
  f n := presheafCoefficients f X n
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simpa only [singularCochainPresheafComplex_d] using
      (coefficients_comp_coboundary f X i).symm

/-- Sheafification retains the literal singular cochain coefficient map.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def sheafComplexCoefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    singularCochainSheafComplex R X ⟶ singularCochainSheafComplex S X :=
  ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapHomologicalComplex
    (.up ℕ)).map (presheafComplexCoefficients f X)

#print axioms presheafComplexCoefficients
#print axioms sheafComplexCoefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
