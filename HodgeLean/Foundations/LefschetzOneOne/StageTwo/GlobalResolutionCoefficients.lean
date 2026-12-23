module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.GlobalSingularCoefficients

@[expose] public section

/-! Coefficient compatibility through global sheafification and injective comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The integral top-open comparison with global injective sections. -/
def integralGlobalResolutionComparison (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) :=
  topOpenToGlobalSingularCochainSheafComplex ℤ X ≫
    ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
      ).mapHomologicalComplex (.up ℕ)).map (toInjectiveResolution X hX)

/-- The rational top-open comparison with the fixed global injective sections. -/
def rationalGlobalResolutionComparison (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) :=
  topOpenToGlobalSingularCochainSheafComplex ℚ X ≫
    ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
      ).mapHomologicalComplex (.up ℕ)).map (singularToConstantInjectiveResolution X hX)

/-- Both top-open coefficient routes to the fixed rational resolution are homotopic. -/
def globalResolutionCoefficientHomotopy (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) :
    Homotopy
      (integralGlobalResolutionComparison X hX ≫
        ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
          ).mapHomologicalComplex (.up ℕ)).map (rationalResolutionMap X))
      (globalRawCoefficients (Int.castAddHom ℚ) X ≫
        rationalGlobalResolutionComparison X hX) := by
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  have h := (Γ.mapHomotopy (resolutionCoefficientHomotopy X hX)).compLeft
    (topOpenToGlobalSingularCochainSheafComplex ℤ X)
  convert h using 1
  · simp only [integralGlobalResolutionComparison, Γ, Functor.map_comp, Category.assoc]
  · simp only [rationalGlobalResolutionComparison, Functor.map_comp, ← Category.assoc]
    change (globalRawCoefficients (Int.castAddHom ℚ) X ≫
      topOpenToGlobalSingularCochainSheafComplex ℚ X) ≫ _ =
      (topOpenToGlobalSingularCochainSheafComplex ℤ X ≫
        globalSheafCoefficients (Int.castAddHom ℚ) X) ≫ _
    rw [globalSheafification_coefficient_square]

/-- The full top-open coefficient square commutes in every cohomological degree. -/
theorem globalResolutionCoefficientHomology (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) (n : ℕ) :
    HomologicalComplex.homologyMap (integralGlobalResolutionComparison X hX) n ≫
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
          ).mapHomologicalComplex (.up ℕ)).map (rationalResolutionMap X)) n =
    HomologicalComplex.homologyMap (globalRawCoefficients (Int.castAddHom ℚ) X) n ≫
      HomologicalComplex.homologyMap (rationalGlobalResolutionComparison X hX) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    (globalResolutionCoefficientHomotopy X hX).homologyMap_eq n

#print axioms globalResolutionCoefficientHomotopy
#print axioms globalResolutionCoefficientHomology
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
