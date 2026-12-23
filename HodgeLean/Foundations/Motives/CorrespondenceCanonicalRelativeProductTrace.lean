module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopCycleChain
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSlantCohomology

@[expose] public section

/-! # Actual relative product trace against the original canonical top cycle
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual relative product trace, in every positive output degree, formed
using a singular chain representing the original canonical top homology class.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, slant products. -/
def canonicalRelativeProductTracePositive (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (P : TopPair.{0}) (q : ℕ) :
    RelativeCohomology ℚ (rightProductPair (TopCat.of (ComplexPoint X)) P)
        (2 * n + (q + 1)) →ₗ[ℚ] RelativeCohomology ℚ P (q + 1) :=
  rightRelativeSlantPositive (TopCat.of (ComplexPoint X)) P (2 * n) q
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX)

end HodgeLean.Foundations.Motives
