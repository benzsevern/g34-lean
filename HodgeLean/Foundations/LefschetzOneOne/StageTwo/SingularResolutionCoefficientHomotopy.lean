module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveComparisonHomotopy
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralRationalResolutionMap

@[expose] public section

/-! Coefficient compatibility of the actual singular-to-injective maps. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The two literal coefficient comparison routes are homotopic. -/
def resolutionCoefficientHomotopy (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) :
    Homotopy
      (toInjectiveResolution X hX ≫ rationalResolutionMap X)
      (sheafComplexCoefficients (Int.castAddHom ℚ) X ≫
        singularToConstantInjectiveResolution X hX) := by
  letI : QuasiIso (constantsToSingularCochainSheafComplex ℤ X) :=
    constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hX
  apply injectiveComparisonHomotopy (constantsToSingularCochainSheafComplex ℤ X)
    _ _ (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).injective
  rw [← Category.assoc, constants_comp_toInjectiveResolution,
    rationalResolutionMap_augmentation, ← Category.assoc,
    ← augmentation_coefficient_square, Category.assoc,
    constants_comp_singularToConstantInjectiveResolution]

/-- Any additive functor retains the coefficient square on homology. -/
theorem resolutionCoefficientHomology (X : TopCat.{0}) {C : Type*} [Category* C] [Abelian C]
    (F : TopCat.Sheaf AddCommGrpCat X ⥤ C) [F.Additive]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) (n : ℕ) :
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℕ)).map (toInjectiveResolution X hX)) n ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.up ℕ)).map (rationalResolutionMap X)) n =
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℕ)).map
        (sheafComplexCoefficients (Int.castAddHom ℚ) X)) n ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.up ℕ)).map
          (singularToConstantInjectiveResolution X hX)) n := by
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    using (F.mapHomotopy (resolutionCoefficientHomotopy X hX)).homologyMap_eq n

#print axioms resolutionCoefficientHomotopy
#print axioms resolutionCoefficientHomology
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
