module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularResolutionCoefficientHomotopy

@[expose] public section

/-! Literal coefficient naturality of the global sheafification comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Coefficients on top-open cochains, evaluated from the actual presheaf map. -/
def globalRawCoefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    globalRawSingularCochainComplex R X ⟶ globalRawSingularCochainComplex S X :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op ⊤)).mapHomologicalComplex
    (.up ℕ)).map (presheafComplexCoefficients f X)

/-- Coefficients on actual global singular sheaf sections. -/
def globalSheafCoefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    globalSingularCochainSheafComplex R X ⟶ globalSingularCochainSheafComplex S X :=
  ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
    ).mapHomologicalComplex (.up ℕ)).map (sheafComplexCoefficients f X)

/-- The literal global sheafification comparison respects coefficients. -/
theorem globalSheafification_coefficient_square {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    globalRawCoefficients f X ≫ topOpenToGlobalSingularCochainSheafComplex S X =
      topOpenToGlobalSingularCochainSheafComplex R X ≫ globalSheafCoefficients f X := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, topOpenToGlobalSingularCochainSheafComplex_f]
  change (presheafCoefficients f X n).app (op ⊤) ≫
    (toSheafify _ (singularCochainPresheaf S X n)).app (op ⊤) =
    (toSheafify _ (singularCochainPresheaf R X n)).app (op ⊤) ≫
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
        (presheafCoefficients f X n)).hom.app (op ⊤)
  exact congrArg (fun k => k.app (op ⊤))
    ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).unit.naturality
      (presheafCoefficients f X n))

#print axioms globalSheafification_coefficient_square
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
