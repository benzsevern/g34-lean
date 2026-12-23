module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Cup projection formula for adjoint integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Integration commutes with multiplication by a pulled-back even class. -/
theorem integration_cup_pullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q r : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hqr : q + r ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) (b : HQ Y (2 * r)) :
    gysin f nX nY (p + r) (q + r) hqr (by omega)
        ((cupProductOf X).cup (by omega) a (homPullback f (2 * r) b)) =
      (cupProductOf Y).cup (by omega) (gysin f nX nY p q (by omega) hd a) b := by
  symm
  apply integration_eq_of_pairing f nX nY (p + r) (q + r) hY hqr (by omega)
  intro c
  unfold pairing
  rw [(cupProductOf Y).assoc (show 2 * q + 2 * r = 2 * (q + r) by omega)
    (show 2 * r + 2 * (nY - (q + r)) = 2 * (nY - q) by omega)
    (by omega) (by omega)]
  change pairing Y nY q (nY - q) (by omega) _ _ = _
  rw [integration_pairing f nX nY p q hY (by omega) hd]
  unfold pairing
  rw [spec_homPullback_cup,
    (cupProductOf X).assoc (show 2 * p + 2 * r = 2 * (p + r) by omega)
      (show 2 * r + 2 * (nY - (q + r)) = 2 * (nY - q) by omega)
      (by omega) (by omega)]

/-- The projection formula transports both output indices explicitly. -/
theorem integration_cup_pullback_indexed {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q r s t : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hs : p + r = s) (ht : q + r = t) (hqt : t ≤ nY)
    (hd : p + nY = q + nX) (a : HQ X (2 * p)) (b : HQ Y (2 * r)) :
    gysin f nX nY s t hqt (by omega)
        ((cupProductOf X).cup (by omega) a (homPullback f (2 * r) b)) =
      (cupProductOf Y).cup (by omega) (gysin f nX nY p q (by omega) hd a) b := by
  obtain rfl : s = p + r := hs.symm
  obtain rfl : t = q + r := ht.symm
  exact integration_cup_pullback f nX nY p q r hY hqt hd a b

/-- Even-degree cup products commute without a sign. -/
theorem even_cup_comm (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q k : ℕ) (h : p + q = k) (a : HQ X (2 * p)) (b : HQ X (2 * q)) :
    (cupProductOf X).cup (k := 2 * k) (by omega) a b =
      (cupProductOf X).cup (k := 2 * k) (by omega) b a := by
  have ht := (cupProductOf X).graded_comm (show 2 * q + 2 * p = 2 * k by omega)
    (show 2 * p + 2 * q = 2 * k by omega) b a
  have he : 2 * q * (2 * p) = 2 * (q * (2 * p)) := by ring
  rw [he, pow_mul, neg_one_sq, one_pow, one_smul] at ht
  exact ht

/-- Multiplying integration of the unit by an even class integrates its pullback. -/
theorem cup_integration_unit {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY c p : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hcp : p + c ≤ nY) (hd : nY = c + nX) (a : HQ Y (2 * p)) :
    (cupProductOf Y).cup (by omega) a
        (gysin f nX nY 0 c (by omega) (by omega) (cupUnit X)) =
      gysin f nX nY p (p + c) hcp (by omega) (homPullback f (2 * p) a) := by
  rw [even_cup_comm Y p c (p + c) rfl]
  have ht := integration_cup_pullback_indexed f nX nY 0 c p p (p + c) hY
    (by omega) (by omega) hcp (by omega) (cupUnit X) a
  rw [cupUnit, (cupProductOf X).one_cup] at ht
  exact ht.symm

end HodgeLean.Foundations.Motives
