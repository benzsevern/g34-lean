module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalRelativeProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportEnlargement

@[expose] public section

/-! # An actual relative product trace retaining the specified target support
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Trace an actual relative product class into its specified target support,
using the original support-enlargement map and original canonical top cycle.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative slant products. -/
def canonicalSupportedProductTracePositive (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (q : ℕ) :
    RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ)
        (2 * n + (q + 1)) →ₗ[ℚ]
      RelativeCohomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) (q + 1) :=
  (canonicalRelativeProductTracePositive X n hX hn (TopPair.ofSubset (X := Y) Sᶜ) q).comp
    (relativeCohomologyMap ℚ (2 * n + (q + 1))
      (productSupportEnlargement (TopCat.of (ComplexPoint X)) Y T S hTS))

/-- The supported trace evaluates on the original relative cross class mapped
through the actual original support-enlargement square.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative slant products. -/
theorem canonicalSupportedProductTracePositive_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (q : ℕ)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + (q + 1)))
    (v : RelativeHomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) (q + 1)) :
    relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) (q + 1)
        (canonicalSupportedProductTracePositive X n hX hn Y T S hTS q β) v =
      relativeCohomologyEquivDualHomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ)
        (2 * n + (q + 1)) β
        (relativeHomologyMap ℚ (2 * n + (q + 1))
          (productSupportEnlargement (TopCat.of (ComplexPoint X)) Y T S hTS)
          (rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X))
            (TopPair.ofSubset (X := Y) Sᶜ) (2 * n) q ⟨n, by omega⟩ (by omega)
            (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX) v)) := by
  unfold canonicalSupportedProductTracePositive canonicalRelativeProductTracePositive
  rw [LinearMap.comp_apply, rightRelativeSlantPositive_evaluation,
    relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  rfl

end HodgeLean.Foundations.Motives
