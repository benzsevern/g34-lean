module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCap

@[expose] public section

/-! # Actual chart caps of the specified canonical supported product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual target chart cap of the canonical supported trace is computed
by evaluating the original product class on the original relative cross of
the canonical top cycle and the chart's normal disk. -/
theorem canonicalSupportedProductTracePositive_chart_cap
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX p r : ℕ) (hX : dim X.left = nX) (hnX : 0 < nX)
    (hY : dim Y.left = (p + 1) + r)
    (T : Set (ComplexPoint X × ComplexPoint Y)) (S : Set (ComplexPoint Y))
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
        (2 * nX + ((2 * p + 1) + 1)))
    (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin (p + 1) → ℂ)))
    (x : ComplexPoint Y) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart Y.hom e) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) (p + 1) e x hx
    let hW := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) (p + 1) e x hx
    let N := flattenedSupportNormalClass (Fin r → ℂ) (p + 1) e x hx S hS hx0
    let v := relativeHomologyMap ℚ (2 * (p + 1)) (a3b4_neighborhoodPairMap W S) N
    let α := canonicalSupportedProductTracePositive X nX hX hnX
      (TopCat.of (ComplexPoint Y)) T S hTS (2 * p + 1) β
    ambientChartCanonicalCapLinear Y (p + 1) r hY e x hx hx0 S hS W hW W.isOpen
        (mem_flattenedSupportNeighborhood (Fin r → ℂ) (p + 1) e x hx) α =
      (relativeCohomologyEquivDualHomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
        (2 * nX + ((2 * p + 1) + 1)) β
        (relativeHomologyMap ℚ (2 * nX + ((2 * p + 1) + 1))
          (productSupportEnlargement (TopCat.of (ComplexPoint X))
            (TopCat.of (ComplexPoint Y)) T S hTS)
          (rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X))
            (TopPair.ofSubset (X := TopCat.of (ComplexPoint Y)) Sᶜ)
            (2 * nX) (2 * p + 1) ⟨nX, by omega⟩ (by omega)
            (canonicalTopCycleChain X nX hX) (canonicalTopCycleChain_boundary X nX hX) v))) •
        standardComplexLocalClass ℚ r := by
  dsimp only
  unfold ambientChartCanonicalCapLinear
  rw [LinearMap.comp_apply, chartCanonicalNormalCapLinear_flattened_evaluation Y
    (p + 1) r hY e x hx hx0 S hS he]
  congr 1
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  exact canonicalSupportedProductTracePositive_evaluation X nX hX hnX
    (TopCat.of (ComplexPoint Y)) T S hTS (2 * p + 1) β _

end HodgeLean.Foundations.Motives
