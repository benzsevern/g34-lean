module

public import HodgeLean.Foundations.Motives.CorrespondenceContractedPrimeIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Trace transport for contracted prime cycles
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A prime with zero generic degree satisfies trace adjunction for every test,
including primes with singular reduced images.
Source: Fulton, Intersection Theory, §§1.4 and 19.1. -/
theorem prime_pushforward_trace_contracted (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = p) (hdeg : a1p_degree f.left z = 0)
    (b : HQ Y (2 * (nY - q))) :
    pairing Y nY q (nY - q) (by omega)
        (ccm3_cycleClass Y q (a1p_pushforward f.left
          (Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X nX p (nY - q) (by omega)
        (cycleComponentSheafClass X z hz) (homPullback f (2 * (nY - q)) b) := by
  rw [← integration_pairing f nX nY p q hY hq hd,
    contracted_prime_integration_eq_zero X Y nX nY p q hX hY hp hq hd f z hz hdeg]
  rw [a1p_pushforward_single, hdeg, Nat.cast_zero, mul_zero]
  have hzero : ccm3_cycleClass Y q (0 : AlgebraicCycle Y.left ℚ) = 0 :=
    (cycleClassAddHom Y q).map_zero
  simp only [Function.locallyFinsuppWithin.single_zero, hzero]

end HodgeLean.Foundations.Motives
