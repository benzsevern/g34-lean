module

public import HodgeLean.Foundations.Motives.CorrespondenceGrading

@[expose] public section

/-! # Additive cycle realization and dimension projections
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Component realization as an additive map on all rational cycles. -/
def cycleClassAddHom (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ) :
    AlgebraicCycle X.left ℚ →+ HQ X (2 * p) where
  toFun := ccm3_cycleClass X p
  map_zero' := by
    have h := (ccm6_cycleClass_linear_aux X p 0 0 0).1
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' c d := (ccm6_cycleClass_linear_aux X p 0 c d).1

/-- Realization in degree `2*p` sees only dimension `n-p`. -/
theorem cycleClass_dimensionProjection (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n)
    (c : AlgebraicCycle X.left ℚ) :
    ccm3_cycleClass X p (dimensionProjection X.left (n - p) c) =
      ccm3_cycleClass X p c := by
  classical
  unfold ccm3_cycleClass
  change (∑ᶠ z : {z : X.left // Order.coheight z = p},
      dimensionProjection X.left (n - p) c z.1 •
        (cycleComponentSheafClass X z.1 z.2 : HQ X (2 * p))) =
    ∑ᶠ z : {z : X.left // Order.coheight z = p},
      c z.1 • (cycleComponentSheafClass X z.1 z.2 : HQ X (2 * p))
  apply finsum_congr
  intro z
  have hsum := height_add_coheight_eq_dimension X z.1
  rw [z.property, hX] at hsum
  have hn : (n : ℕ∞) = (n - p : ℕ) + (p : ℕ) := by
    norm_cast
    omega
  rw [hn] at hsum
  have hz : Order.height z.1 = (n - p : ℕ) :=
    WithTop.add_right_cancel (ENat.natCast_ne_top p) hsum
  rw [dimensionProjection_apply, if_pos hz]

end HodgeLean.Foundations.Motives
