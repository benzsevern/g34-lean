module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # Source degree transport for actual cycle-class integration
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Transporting the original source codimension transports both the actual
cycle class and the source argument of the original adjoint integration. -/
theorem gysin_cycleClass_degree_congr
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p p' q : ℕ) (hpp' : p = p') (hq : q ≤ nY)
    (hd : p + nY = q + nX) (hd' : p' + nY = q + nX)
    (γ : AlgebraicCycle X.left ℚ) :
    gysin f nX nY p q hq hd (ccm3_cycleClass X p γ) =
      gysin f nX nY p' q hq hd' (ccm3_cycleClass X p' γ) := by
  subst p'
  rfl

end HodgeLean.Foundations.Motives
