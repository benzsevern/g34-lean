module

public import HodgeLean.Foundations.Motives.CorrespondenceCompositionRealization
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationComposition
public import HodgeLean.Foundations.Motives.CorrespondenceProductIntegrationCup

@[expose] public section

/-! # Cohomological composition of correspondences
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
/-- Pull-cup integration respects the literal triple-product composition. -/
theorem cohomAction_compose (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (nX nY nZ p q k c d e : ℕ)
    (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (hq : q ≤ nY) (hk : k ≤ nZ)
    (h₁ : p + c = q + nX) (h₂ : q + d = k + nY) (h₃ : c + d = e + nY)
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (Δ : a3i_ChowTotal (gagam_product Y Z).left)
    (hΓ : Γ ∈ chowPiece (gagam_product X Y).left (c : ℤ))
    (hΔ : Δ ∈ chowPiece (gagam_product Y Z).left (d : ℤ))
    (a : HQ X (2 * p)) :
    cohomAction X Z nX nZ p k e hk (by omega) (compose X Y Z Γ Δ) a =
      cohomAction Y Z nY nZ q k d hk h₂ Δ
        (cohomAction X Y nX nY p q c hq h₁ Γ a) := by
  let A := gagam_product X Y
  let B := gagam_product Y Z
  let C := gagam_product X Z
  let T := gagam_product A Z
  let p12 : T ⟶ A := CartesianMonoidalCategory.fst A Z
  let p23 : T ⟶ B := a2_p23 X Y Z
  let p13 : T ⟶ C := a2_p13 X Y Z
  let a1 : A ⟶ X := CartesianMonoidalCategory.fst X Y
  let a2 : A ⟶ Y := CartesianMonoidalCategory.snd X Y
  let b1 : B ⟶ Y := CartesianMonoidalCategory.fst Y Z
  let b2 : B ⟶ Z := CartesianMonoidalCategory.snd Y Z
  let c1 : C ⟶ X := CartesianMonoidalCategory.fst X Z
  let c2 : C ⟶ Z := CartesianMonoidalCategory.snd X Z
  let G := realize A c Γ
  let D := realize B d Δ
  let U : HQ A (2 * (p + c)) := (cupProductOf A).cup (by omega) (homPullback a1 (2 * p) a) G
  let V : HQ T (2 * (c + d)) := (cupProductOf T).cup (by omega)
    (homPullback p12 (2 * c) G) (homPullback p23 (2 * d) D)
  let W : HQ T (2 * (p + c + d)) := (cupProductOf T).cup (by omega)
    (homPullback p12 (2 * (p + c)) U) (homPullback p23 (2 * d) D)
  have hA := correspondence_product_dimension X Y nX nY hX hY
  have hB := correspondence_product_dimension Y Z nY nZ hY hZ
  have hC := correspondence_product_dimension X Z nX nZ hX hZ
  have hT := correspondence_product_dimension A Z (nX + nY) nZ hA hZ
  have he : e ≤ nX + nZ := by omega
  have hpe : p + e ≤ nX + nZ := by omega
  have hqd : q + d ≤ nY + nZ := by omega
  have hreal := realize_compose X Y Z nX nY nZ c d e hX hY hZ he h₃ Γ Δ hΓ hΔ
  change realize C e (compose X Y Z Γ Δ) =
    gysin p13 ((nX + nY) + nZ) (nX + nZ) (c + d) e he (by omega) V at hreal
  have hfirst : p13 ≫ c1 = p12 ≫ a1 := by
    dsimp [p13, c1, p12, a1, a2_p13]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hlast : p13 ≫ c2 = p23 ≫ b2 := by
    dsimp [p13, c2, p23, b2, a2_p13, a2_p23]
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
  have hpull : homPullback p13 (2 * p) (homPullback c1 (2 * p) a) =
      homPullback p12 (2 * p) (homPullback a1 (2 * p) a) := by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp, hfirst,
      spec_homPullback_comp, LinearMap.comp_apply]
  have hW : (cupProductOf T).cup (by omega) V
      (homPullback p13 (2 * p) (homPullback c1 (2 * p) a)) = W := by
    rw [even_cup_comm T (c + d) p (p + c + d) (by omega), hpull]
    dsimp only [V, W, U]
    rw [spec_homPullback_cup]
    exact ((cupProductOf T).assoc (by omega) (by omega) (by omega) (by omega) _ _ _).symm
  have hleft : (cupProductOf C).cup (by omega) (homPullback c1 (2 * p) a)
      (realize C e (compose X Y Z Γ Δ)) =
      gysin p13 ((nX + nY) + nZ) (nX + nZ) (p + c + d) (p + e) hpe (by omega) W := by
    rw [hreal, even_cup_comm C p e (p + e) rfl]
    have h := integration_cup_pullback_indexed p13 ((nX + nY) + nZ) (nX + nZ)
      (c + d) e p (p + c + d) (p + e) hC (by omega) (by omega) hpe (by omega)
      V (homPullback c1 (2 * p) a)
    rw [hW] at h
    exact h.symm
  have hright := integration_product_cup X Y Z nX nY nZ (p + c) q d
    hX hY hZ hq (by omega) hqd U D
  unfold cohomAction
  change gysin c2 (nX + nZ) nZ (p + e) k hk (by omega)
      ((cupProductOf C).cup (by omega) (homPullback c1 (2 * p) a)
        (realize C e (compose X Y Z Γ Δ))) =
    gysin b2 (nY + nZ) nZ (q + d) k hk (by omega)
      ((cupProductOf B).cup (by omega)
        (homPullback b1 (2 * q) (gysin a2 (nX + nY) nY (p + c) q hq (by omega) U)) D)
  rw [hleft, hright]
  have hl := integration_comp p13 c2 ((nX + nY) + nZ) (nX + nZ) nZ
    (p + c + d) (p + e) k hC hZ hpe hk (by omega) (by omega) W
  have hr := integration_comp p23 b2 ((nX + nY) + nZ) (nY + nZ) nZ
    (p + c + d) (q + d) k hB hZ hqd hk (by omega) (by omega) W
  exact hl.symm.trans ((congrArg (fun (f : T ⟶ Z) =>
    gysin f ((nX + nY) + nZ) nZ (p + c + d) k hk (by omega) W) hlast).trans hr)

end HodgeLean.Foundations.Motives
