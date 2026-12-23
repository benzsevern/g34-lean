module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapLinear

@[expose] public section

/-! # Actual ambient restriction followed by the original chart-normal cap
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Restrict the original ambient supported class and apply the actual
chart-normal cap linear map on the specified neighbourhood.
Source: Hatcher, Algebraic Topology, §3.3, naturality of relative cap. -/
def ambientChartCanonicalCapLinear (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) Sᶜ) (2 * p) →ₗ[ℚ]
      RelativeHomology ℚ (puncturedPair ℂ r) (2 * r) :=
  (chartCanonicalNormalCapLinear X p r hX e x hx hx0 S hS U hUe hU hxU).comp
    (relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap U S))

end HodgeLean.Foundations.Motives
