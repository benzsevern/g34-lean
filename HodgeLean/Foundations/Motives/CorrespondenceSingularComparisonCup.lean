module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComparisonCocycle
public import HodgeLean.Foundations.Motives.CorrespondenceSingularTopOpenCupCocycle
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupCocycleClass
public import HodgeLean.Foundations.Motives.CorrespondenceSingularHypercohomologyCupCocycle

@[expose] public section

/-! # Multiplicativity of the retained singular hypercohomology comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained singular-to-sheaf comparison preserves the actual Alexander--Whitney cohomology cup. -/
theorem singularToSheafHypercohomology_cup (X : Over (Spec ↧ℂ))
    (A : NonnegativeInjectiveComplexResolution
      (AlgebraicTopology.Singular.singularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))))
    (p q : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) p)
    (b : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) q) :
    letI := singularPresheafResolutionTensorComparison_quasiIso ℚ (TopCat.of (ComplexPoint X)) A A
    HodgeLean.Adapters.singularToSheafHypercohomology X ℚ (p + q)
      (HodgeLean.Foundations.Singular.cup (TopCat.of (ComplexPoint X)) rfl a b) =
    presheafHypercohomologyProduct X A (singularCochainPresheafComplexProduct ℚ _) p q
      (HodgeLean.Adapters.singularToSheafHypercohomology X ℚ p a)
      (HodgeLean.Adapters.singularToSheafHypercohomology X ℚ q b) := by
  let Y := TopCat.of (ComplexPoint X)
  letI := singularPresheafResolutionTensorComparison_quasiIso ℚ Y A A
  obtain ⟨u, rfl⟩ := HodgeLean.Foundations.Singular.cohomologyClass_surjective Y p a
  obtain ⟨v, rfl⟩ := HodgeLean.Foundations.Singular.cohomologyClass_surjective Y q b
  let P := presheafHypercohomologyProduct X A (singularCochainPresheafComplexProduct ℚ Y) p q
  have hc := singularToSheafHypercohomology_cocycle X (p + q) (singularCupCocycle ℚ Y p q u v)
  have ht := singularTopOpenCocycle_cup ℚ Y p q u v
  have hu := singularToSheafHypercohomology_cocycle X p u
  have hv := singularToSheafHypercohomology_cocycle X q v
  exact (congrArg (HodgeLean.Adapters.singularToSheafHypercohomology X ℚ (p + q))
    (singularCupCocycle_class ℚ Y p q u v)).trans
      (hc.trans ((congrArg (singularPresheafCocycleClass X ℚ (p + q)) ht).trans
        ((singularHypercohomologyProduct_cocycle X ℚ A p q
          (singularTopOpenCocycle ℚ Y p u) (singularTopOpenCocycle ℚ Y q v)).symm.trans
            (congrArg₂ (fun x y => P x y) hu.symm hv.symm))))

end HodgeLean.Foundations.Motives
