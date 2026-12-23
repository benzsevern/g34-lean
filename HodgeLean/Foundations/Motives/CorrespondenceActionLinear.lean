module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Linear calculus for correspondence actions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Adjoint integration is a rational linear map. -/
def integrationLinear {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX) : HQ X (2 * p) →ₗ[ℚ] HQ Y (2 * q) where
  toFun := gysin f nX nY p q hq hd
  map_add' a b := by
    symm
    apply integration_eq_of_pairing f nX nY p q hY hq hd
    intro c
    have ha := integration_pairing f nX nY p q hY hq hd a c
    have hb := integration_pairing f nX nY p q hY hq hd b c
    unfold pairing at ha hb ⊢
    simp only [map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) ha hb
  map_smul' r a := by
    symm
    apply integration_eq_of_pairing f nX nY p q hY hq hd
    intro c
    have ha := integration_pairing f nX nY p q hY hq hd a c
    unfold pairing at ha ⊢
    simp only [map_smul, LinearMap.smul_apply]
    exact congrArg (r • ·) ha

/-- Integration sends the zero class to zero. -/
theorem integration_zero {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + nY = q + nX) :
    gysin f nX nY p q hq hd 0 = 0 :=
  (integrationLinear f nX nY p q hY hq hd).map_zero

/-- Fixing a Chow correspondence gives a rational linear cohomological action. -/
def cohomActionLinear (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) :
    HQ X (2 * p) →ₗ[ℚ] HQ Y (2 * q) :=
  (integrationLinear (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y)
    (nX + nY) nY (p + c) q hY hq (by omega)).comp
    (((cupProductOf (gagam_product X Y)).cup (by omega)).flip
      (realize (gagam_product X Y) c Γ) |>.comp
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * p)))

/-- Every correspondence sends the zero input to zero. -/
theorem cohomAction_zero (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) :
    cohomAction X Y nX nY p q c hq hd Γ 0 = 0 :=
  (cohomActionLinear X Y nX nY p q c hY hq hd Γ).map_zero

/-- A correspondence with zero realization has zero action on every input. -/
theorem cohomAction_eq_zero_of_realize_eq_zero (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (hΓ : realize (gagam_product X Y) c Γ = 0) (a : HQ X (2 * p)) :
    cohomAction X Y nX nY p q c hq hd Γ a = 0 := by
  unfold cohomAction
  rw [hΓ, map_zero]
  exact integration_zero _ _ _ _ _ hY _ _

end HodgeLean.Foundations.Motives
