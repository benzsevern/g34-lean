module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalNormalCap
public import HodgeLean.Foundations.Motives.CorrespondenceCenteredNormalCoordinates

@[expose] public section

/-! # Actual canonical cap of a relative class in a centered normal chart
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transport the actual relative class through its literal normal support
pair, cap the actual canonical point restriction, and project to tangential
normal coordinates.
Source: Hatcher, Algebraic Topology, §§2.2 and 3.3; Bott--Tu, §6. -/
def chartCanonicalNormalCap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    (α : RelativeCohomology ℚ (neighborhoodSupportComplementPair U S) (2 * p)) :
    RelativeHomology ℚ (puncturedPair ℂ r) (2 * r) :=
  let f := chartNormalCoordinateMap e U hUe
  let g := chartCenteredTangentialCoordinateMap e x U hUe
  let J := centeredNormalPointIntersectionPair e x hx hx0 U hUe
  let v := relativeHomologyMap ℚ (2 * (p + r)) J
    ((neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * (p + r))).inv.hom
      (localOrientation (TopCat.of (ComplexPoint X)) (2 * (p + r))
        (canonicalTopCycle X (p + r) hX) x))
  let w := (show 2 * p + 2 * r = 2 * (p + r) by omega).symm ▸ v
  relativeHomologyMap ℚ (2 * r) (ccm17_normalPair (TopCat.of U) r g)
    (supportedCapCohomologyLinear (TopCat.of U)
      (ccm17_zeroSupport (TopCat.of U) p f) (ccm17_zeroSupport (TopCat.of U) r g)
      (2 * p) (2 * r)
      (relativeCohomologyMap ℚ (2 * p) (chartNormalSupportPairIso e S hS U hUe).inv α) w)

end HodgeLean.Foundations.Motives
