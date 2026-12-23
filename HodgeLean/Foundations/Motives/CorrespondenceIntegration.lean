module

public import HodgeLean.Foundations.Motives.CorrespondencePerfectPairingProof
public import HodgeLean.Adapters.AbelianHomPullbackDegrees

@[expose] public section

/-! # Adjoint integration calculus for correspondence actions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The selected integration class satisfies its defining adjoint equation. -/
theorem integration_pairing {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) (b : HQ Y (2 * (nY - q))) :
    pairing Y nY q (nY - q) (by omega) (gysin f nX nY p q hq hd a) b =
      pairing X nX p (nY - q) (by omega) a
        (homPullback f (2 * (nY - q)) b) := by
  let l : HQ Y (2 * (nY - q)) →ₗ[ℚ] ℚ :=
    (trace X nX).comp (((cupProductOf X).cup (by omega) a).comp
      (homPullback f (2 * (nY - q))))
  have hex := (perfect_pairing_projective Y nY q (nY - q) hY (by omega) l).exists
  exact Classical.epsilon_spec hex b

/-- Testing against every complementary class identifies the selected integration class. -/
theorem integration_eq_of_pairing {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) (b : HQ Y (2 * q))
    (hb : ∀ c : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega) b c =
        pairing X nX p (nY - q) (by omega) a
          (homPullback f (2 * (nY - q)) c)) :
    b = gysin f nX nY p q hq hd a := by
  let l : HQ Y (2 * (nY - q)) →ₗ[ℚ] ℚ :=
    (trace X nX).comp (((cupProductOf X).cup (by omega) a).comp
      (homPullback f (2 * (nY - q))))
  exact (perfect_pairing_projective Y nY q (nY - q) hY (by omega) l).unique
    hb (integration_pairing f nX nY p q hY hq hd a)

/-- The adjoint equation allows any equal complementary-degree index. -/
theorem integration_pairing_indexed {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q d : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX) (hc : q + d = nY)
    (a : HQ X (2 * p)) (b : HQ Y (2 * d)) :
    pairing Y nY q d hc (gysin f nX nY p q hq hd a) b =
      pairing X nX p d (by omega) a (homPullback f (2 * d) b) := by
  obtain rfl : d = nY - q := by omega
  exact integration_pairing f nX nY p q hY hq hd a b

end HodgeLean.Foundations.Motives
