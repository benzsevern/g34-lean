module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalComparisonNormalization
public import HodgeLean.Adapters.CupCocycleSheafDefs

@[expose] public section

/-! # The original singular comparison through its actual edge map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The original singular-to-hypercohomology comparison uses the actual global-cochain map and its original regrading. -/
theorem singularToSheafHypercohomology_eq_edge (X : Over (Spec ↧ℂ)) (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    HodgeLean.Adapters.singularToSheafHypercohomology X ℚ n v =
      globalSectionsToHypercohomology X (singularCochainSheafComplexInt X ℚ) (n : ℤ)
        (HomologicalComplex.homologyMap (globalSectionsSingularCochainComplexIntIsoExtendField ℚ X).inv (n : ℤ)
          (((AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))).extendHomologyIso
            ComplexShape.embeddingUpNat (j := n) rfl).inv
            (singularGlobalCohomologyMap (TopCat.of (ComplexPoint X)) n v))) := by
  rw [singularGlobalCohomologyMap_eq_topOpen]
  rfl

end HodgeLean.Foundations.Motives
