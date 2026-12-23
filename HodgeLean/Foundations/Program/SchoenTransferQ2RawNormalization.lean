module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import HodgeLean.Foundations.ComplexSheafSingularDefs

@[expose] public section

/-! Compatibility of the ordinary singular and top-open cochain identifications. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.Q2

/-- The global cochain comparison uses the existing ordinary-to-raw identification. -/
theorem singularGlobalComparison_homology (X : TopCat.{0}) (n : ℕ)
    (v : Cohomology ℚ X n) :
    HomologicalComplex.homologyMap (singularGlobalComparison X) n
      ((((SingularCochainComplex ℚ X).sc n).mapHomologyIso
        (forget₂ (ModuleCat ℚ) AddCommGrpCat)).inv v) =
    HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ X) n
      (ordinarySingularCohomologyEquivGlobalRaw ℚ X n v) := by
  simp only [singularGlobalComparison, HomologicalComplex.homologyMap_comp,
    ConcreteCategory.comp_apply]
  apply congrArg (HomologicalComplex.homologyMap
    (topOpenToGlobalSingularCochainSheafComplex ℚ X) n)
  change HomologicalComplex.homologyMap (globalRawSingularCochainComplexIso ℚ X).inv n
      (HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat ℚ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
          (singularCochainComplexIsoTopOpen ℚ X).hom) n
        ((((SingularCochainComplex ℚ X).sc n).mapHomologyIso
          (forget₂ (ModuleCat ℚ) AddCommGrpCat)).inv v)) =
    HomologicalComplex.homologyMap (globalRawSingularCochainComplexIso ℚ X).inv n
      ((topOpenForgottenSingularCochainHomologyIso ℚ X n).inv
        ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
          (HomologicalComplex.homologyMap (singularCochainComplexIsoTopOpen ℚ X).hom n) v))
  apply congrArg (HomologicalComplex.homologyMap (globalRawSingularCochainComplexIso ℚ X).inv n)
  have H := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.up ℕ) n).map
      (singularCochainComplexIsoTopOpen ℚ X).hom)
    (forget₂ (ModuleCat ℚ) AddCommGrpCat)
  exact (ConcreteCategory.congr_hom H v).symm

end HodgeLean.Foundations.Program.Q2
