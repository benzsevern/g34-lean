module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalChartPointMap
public import HodgeLean.Foundations.Motives.CorrespondencePointNormalIntersection
public import HodgeLean.Foundations.Motives.CorrespondenceNormalCapProjection

@[expose] public section

/-! # Exact normal cap of the original canonical top cycle in an analytic chart
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In centered analytic normal coordinates, the actual cap of the canonical
top cycle has exactly the original complementary complex local orientation.
Source: Hatcher, Algebraic Topology, §§2.2 and 3.3; Bott--Tu, §6. -/
theorem canonicalTopCycle_normal_cap_projection (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) [SmoothOfRelativeDimension (p + q) X.hom] (hX : dim X.left = p + q)
    (e : OpenPartialHomeomorph (ComplexPoint X) (Fin (p + q) → ℂ))
    (he : ContMDiffOn 𝓘(ℂ, Fin (p + q) → ℂ) 𝓘(ℂ, Fin (p + q) → ℂ) ω e e.source)
    (x : ComplexPoint X) (hx : x ∈ e.source) (he0 : e x = 0)
    (U : Set (ComplexPoint X)) (hU : IsOpen U) (hxU : x ∈ U) (hUe : U ⊆ e.source)
    (f : C(U, Fin p → ℂ)) (g : C(U, Fin q → ℂ))
    (hfg : ∀ y : U, hc9k_appendCoordinates f g y = e y)
    (hzero : ∀ y : U, f y = 0 → g y = 0 → y.val = x) :
    let J := pointNormalIntersectionPair (TopCat.of (ComplexPoint X)) U x p q f g hzero
    let v := relativeHomologyMap ℚ (2 * (p + q)) J
      ((neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * (p + q))).inv.hom
        (localOrientation (TopCat.of (ComplexPoint X)) (2 * (p + q))
          (canonicalTopCycle X (p + q) hX) x))
    let w := (show 2 * p + 2 * q = 2 * (p + q) by omega).symm ▸ v
    relativeHomologyMap ℚ (2 * q) (ccm17_normalPair (TopCat.of U) q g)
      (supportedCapCohomologyLinear (TopCat.of U)
        (ccm17_zeroSupport (TopCat.of U) p f) (ccm17_zeroSupport (TopCat.of U) q g)
        (2 * p) (2 * q) (ccm17_normalClass (TopCat.of U) p f) w) =
      standardComplexLocalClass ℚ q := by
  dsimp only
  apply normal_cap_projection_normalized
  have hcancel {P : TopPair.{0}} {m n : ℕ} (h : m = n)
      (v : RelativeHomology ℚ P n) : h ▸ (h.symm ▸ v) = v := by
    subst n
    rfl
  rw [hcancel, ← LinearMap.comp_apply, ← relativeHomologyMap_comp]
  apply canonicalTopCycle_centered_chart_point_map X (p + q) hX e he x hx he0 U hU hxU hUe
  intro y
  exact hfg y

end HodgeLean.Foundations.Motives
