module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCap
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization
public import HodgeLean.Adapters.NormalConeB4aGysinEvaluation

@[expose] public section

/-! # Original normalized prime caps in every specified flattened chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-- Every original normalized prime representative has coefficient one in
the actual flattened cap of every specified holomorphic support chart.
Source: Fulton, Intersection Theory, §19.1; Borel--Haefliger (1961), §2. -/
theorem normalized_prime_fixed_flattened_chart_cap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r) (z : X.left)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))ᶜ) (2 * p))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)) p β)
    (x : ComplexPoint X)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (hx : x ∈ e.source)
    (hxS : x ∈ a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom
      (Function.locallyFinsuppWithin.single z (1 : ℚ)) ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart X.hom e) :
    let S : Set (ComplexPoint X) := a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
    ambientChartCanonicalCapLinear X p r hX e x hx ((hS x hx).mp hxS) S hS W
      (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx) W.isOpen
      (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx) β =
        standardComplexLocalClass ℚ r := by
  dsimp only
  unfold ambientChartCanonicalCapLinear
  rw [LinearMap.comp_apply]
  let S : Set (ComplexPoint X) := a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))
  let W : Set (ComplexPoint X) := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
  let hW := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx
  let hx0 := (hS x hx).mp hxS
  have hx' : x ∈ cycleComponentSupport X z := by rwa [← prime_cycle_analytic_support]
  have hm := prime_cycle_analytic_multiplicity X z x hx'
  have hv := a3b4a_gysin_normal_evaluation_of_cycleClass X.hom
    (Function.locallyFinsuppWithin.single z (1 : ℚ)) p β hβ r e hS x hx hxS he
  let α : RelativeCohomology ℚ (neighborhoodSupportComplementPair W S) (2 * p) :=
    relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap W S) β
  have heval := chartCanonicalNormalCapLinear_flattened_evaluation X p r hX e x hx hx0 S hS he α
  have hs := congrArg (fun a : ℚ => a • standardComplexLocalClass ℚ r) (hv.trans hm)
  exact heval.trans (hs.trans (one_smul ℚ _))

end HodgeLean.Foundations.Motives
