module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeCappedTransport
public import HodgeLean.Foundations.Motives.CorrespondenceIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # Proper trace comparison on individual prime cycles
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Proper pushforward of an actual prime cycle satisfies the trace adjunction
against every complementary rational cohomology class. -/
theorem prime_pushforward_trace (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = p) (b : HQ Y (2 * (nY - q))) :
    pairing Y nY q (nY - q) (by omega)
        (ccm3_cycleClass Y q (a1p_pushforward f.left
          (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X nX p (nY - q) (by omega)
        (cycleComponentSheafClass X z hz) (homPullback f (2 * (nY - q)) b) := by
  exact (prime_pushforward_trace_iff_homology_degree X Y nX nY p q hX hY hp hq
    hd f z hz).mpr (primeCappedClass_transport X Y nX nY p q hX hY hp hq hd f z hz) b

end HodgeLean.Foundations.Motives
