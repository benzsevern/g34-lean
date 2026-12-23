module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularConstantCoefficients
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularComplexCoefficients

@[expose] public section

/-! Sheafification of the literal constant coefficient square. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Sheafification retains the literal coefficient square for the constant augmentation.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem constantSheaf_coefficient_square {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    (TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom f) ≫
      constantsToSingularCochainZeroSheaf S X =
    constantsToSingularCochainZeroSheaf R X ≫ (sheafComplexCoefficients f X).f 0 := by
  change (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
      ((Functor.const (Opens X)ᵒᵖ).map (AddCommGrpCat.ofHom f)) ≫
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
      (constantsToSingularCochainZero S X) =
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
      (constantsToSingularCochainZero R X) ≫
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map (presheafCoefficients f X 0)
  rw [← Functor.map_comp, ← Functor.map_comp, constantPresheaf_coefficient_square]

#print axioms constantSheaf_coefficient_square
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
