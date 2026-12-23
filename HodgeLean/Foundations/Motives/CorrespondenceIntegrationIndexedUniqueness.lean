module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Original adjoint integration detected at any equal complementary degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Testing at the specified complementary degree identifies the original
adjoint integration class without transporting individual test classes.
Source: Hatcher, Algebraic Topology, §3.3, Poincare duality. -/
theorem integration_eq_of_pairing_indexed {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q d : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX) (hc : q + d = nY)
    (a : HQ X (2 * p)) (b : HQ Y (2 * q))
    (hb : ∀ c : HQ Y (2 * d),
      pairing Y nY q d hc b c = pairing X nX p d (by omega) a (homPullback f (2 * d) c)) :
    b = gysin f nX nY p q hq hd a := by
  obtain rfl : d = nY - q := by omega
  exact integration_eq_of_pairing f nX nY p q hY hq hd a b hb

end HodgeLean.Foundations.Motives
