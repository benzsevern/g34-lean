module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs

@[expose] public section

/-! # Single-cycle realization with its original coefficient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A single component keeps its coefficient under cycle realization. -/
theorem cycleClass_single (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (x : X.left) (hx : Order.coheight x = p) (r : ℚ) :
    ccm3_cycleClass X p (by
      classical
      exact Function.locallyFinsuppWithin.single x r) =
      r • cycleComponentSheafClass X x hx := by
  classical
  unfold ccm3_cycleClass
  change (∑ᶠ z : {z : X.left // Order.coheight z = p},
    (Function.locallyFinsuppWithin.single x r : AlgebraicCycle X.left ℚ) z.1 •
      (cycleComponentSheafClass X z.1 z.2 : HQ X (2 * p))) = _
  rw [finsum_eq_single _ ⟨x, hx⟩ (fun z hz => ?_)]
  · simp only [Function.locallyFinsuppWithin.single_apply, ite_true]
  · have hne : z.val ≠ x := fun h => hz (Subtype.ext h)
    simp only [Function.locallyFinsuppWithin.single_apply, hne, Ne.symm hne,
      ite_false, zero_smul]


end HodgeLean.Foundations.Motives
