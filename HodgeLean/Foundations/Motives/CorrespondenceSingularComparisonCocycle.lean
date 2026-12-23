module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComparisonEdge
public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalCocycleClass
public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalRegradeCanonical
public import HodgeLean.Foundations.Motives.CorrespondenceGlobalCycleIntegerExtensionClass
public import HodgeLean.Foundations.Motives.CorrespondenceSingularIntegerCocycleComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCocycleClass

@[expose] public section

/-! # Evaluation of the retained singular hypercohomology comparison on cocycles
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained singular-to-sheaf comparison sends an actual cocycle to its sheafified top-open class. -/
theorem singularToSheafHypercohomology_cocycle (X : Over (Spec ↧ℂ)) (n : ℕ)
    (a : Cocycle ℚ (TopCat.toSSet.obj (TopCat.of (ComplexPoint X))) n) :
    HodgeLean.Adapters.singularToSheafHypercohomology X ℚ n
      (HodgeLean.Foundations.Singular.cohomologyClass (TopCat.of (ComplexPoint X)) n a) =
    singularPresheafCocycleClass X ℚ n (singularTopOpenCocycle ℚ (TopCat.of (ComplexPoint X)) n a) := by
  let Y := TopCat.of (ComplexPoint X)
  let I := AlgebraicTopology.Singular.singularCochainSheafComplex ℚ Y
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  rw [singularToSheafHypercohomology_eq_edge, singularGlobalCohomologyMap_cocycle,
    singularGlobalRegrade_eq_canonical]
  exact (congrArg (globalSectionsToHypercohomology X (I.extend ComplexShape.embeddingUpNat) (n : ℤ))
    (globalCycleIntegerExtension_class Y I n
      (HomologicalComplex.cyclesMap (HodgeLean.Foundations.Program.singularGlobalComparison Y) n
        (singularForgottenCocycleCycle ℚ Y n a)))).trans
    (congrArg (fun z => globalSectionsToHypercohomology X (I.extend ComplexShape.embeddingUpNat) (n : ℤ)
      (G.homologyπ (n : ℤ) z)) (singularIntegerCocycle_comparison Y n a))

end HodgeLean.Foundations.Motives
