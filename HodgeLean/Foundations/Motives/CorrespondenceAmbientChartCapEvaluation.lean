module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCap
public import HodgeLean.Foundations.Motives.CorrespondencePrimeFixedChartCap

@[expose] public section

/-! # The original ambient chart cap reads its actual normal coefficient
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original ambient chart cap equals its actual restricted normal
coefficient times the fixed tangential complex orientation.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem ambientChartCanonicalCapLinear_flattened_evaluation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart X.hom e)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) Sᶜ) (2 * p)) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
    ambientChartCanonicalCapLinear X p r hX e x hx hx0 S hS W
      (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx) W.isOpen
      (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx) β =
      (relativeCohomologyEquivDualHomology ℚ _ (2 * p)
        (relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap W S) β)
        (flattenedSupportNormalClass (Fin r → ℂ) p e x hx S hS hx0)) •
          standardComplexLocalClass ℚ r := by
  dsimp only
  unfold ambientChartCanonicalCapLinear
  rw [LinearMap.comp_apply]
  exact chartCanonicalNormalCapLinear_flattened_evaluation X p r hX e x hx hx0 S hS he _

example := normalized_prime_fixed_flattened_chart_cap

end HodgeLean.Foundations.Motives
