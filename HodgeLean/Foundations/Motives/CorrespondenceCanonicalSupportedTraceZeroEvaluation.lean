module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossDegreeZero

@[expose] public section

/-! # Actual canonical supported terminal slants retain cross evaluation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original supported terminal trace evaluates on the original relative
zero-input cross through its original support enlargement.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem canonicalSupportedProductTraceZero_evaluation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + 0))
    (v : RelativeHomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) 0) :
    relativeCohomologyEquivDualHomology ℚ _ 0
      (canonicalSupportedProductTraceZero X n hX hn Y T S hTS β) v =
      relativeCohomologyEquivDualHomology ℚ _ (2 * n + 0) β
        (relativeHomologyMap ℚ (2 * n + 0) (productSupportEnlargement (TopCat.of (ComplexPoint X)) Y T S hTS)
          (rightRelativeCrossHomologyDegreeZero (TopCat.of (ComplexPoint X))
            (TopPair.ofSubset (X := Y) Sᶜ) (2 * n) ⟨n, by omega⟩ (by omega)
            (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX) v)) := by
  unfold canonicalSupportedProductTraceZero
  rw [LinearMap.comp_apply, rightRelativeSlantDegreeZero_evaluation,
    relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  rfl

example := @canonicalSupportedProductTraceZero_evaluation

end HodgeLean.Foundations.Motives
