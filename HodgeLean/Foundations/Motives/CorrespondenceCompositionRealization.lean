module

public import HodgeLean.Foundations.Motives.CorrespondenceProductIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceFoundationProofs
public import HodgeLean.Foundations.Motives.CorrespondenceSmoothActionRealization

@[expose] public section

/-! # Realization of triple-product composition
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
/-- The literal Chow composite realizes as integration of the two pulled-back classes. -/
theorem realize_compose (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (nX nY nZ c d e : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (he : e ≤ nX + nZ) (hd : c + d = e + nY)
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (Δ : a3i_ChowTotal (gagam_product Y Z).left)
    (hΓ : Γ ∈ chowPiece (gagam_product X Y).left (c : ℤ))
    (hΔ : Δ ∈ chowPiece (gagam_product Y Z).left (d : ℤ)) :
    realize (gagam_product X Z) e (compose X Y Z Γ Δ) =
      gysin (X := gagam_product (gagam_product X Y) Z) (Y := gagam_product X Z)
        (a2_p13 X Y Z) ((nX + nY) + nZ) (nX + nZ) (c + d) e he (by omega)
        ((cupProductOf (gagam_product (gagam_product X Y) Z)).cup (by omega)
          (homPullback (X := gagam_product X Y) (Y := gagam_product (gagam_product X Y) Z)
            (CartesianMonoidalCategory.fst (gagam_product X Y) Z) (2 * c)
            (realize (gagam_product X Y) c Γ))
          (homPullback (X := gagam_product Y Z) (Y := gagam_product (gagam_product X Y) Z)
            (a2_p23 X Y Z) (2 * d) (realize (gagam_product Y Z) d Δ))) := by
  let A := gagam_product X Y
  let B := gagam_product Y Z
  let T := gagam_product A Z
  let C := gagam_product X Z
  let p12 : T ⟶ A := CartesianMonoidalCategory.fst A Z
  let p23 : T ⟶ B := a2_p23 X Y Z
  let p13 : T ⟶ C := a2_p13 X Y Z
  haveI : Smooth p12.left := by
    change Smooth (Limits.pullback.fst A.hom Z.hom)
    infer_instance
  haveI : Smooth p23.left := MorphismProperty.of_isPullback
    (a2g_isPullback_p23 (X := X) (Y := Y) (Z := Z)).flip (inferInstance : Smooth X.hom)
  haveI : IsProper p13.left := proper_of_projective_over p13
  have hA : TopologicalSpace.dim A.left = nX + nY :=
    correspondence_product_dimension X Y nX nY hX hY
  have hT : TopologicalSpace.dim T.left = (nX + nY) + nZ :=
    correspondence_product_dimension A Z (nX + nY) nZ hA hZ
  have hC : TopologicalSpace.dim C.left = nX + nZ :=
    correspondence_product_dimension X Z nX nZ hX hZ
  have ha := flat_mem_piece p12 c Γ hΓ
  have hb := flat_mem_piece p23 d Δ hΔ
  have hmul := chow_multiplication_realization_aux T ((nX + nY) + nZ)
    c d hT (by omega) (flat T A p12 Γ) (flat T B p23 Δ) ha hb
  have hpush := proper_pushforward_gysin_aux T C ((nX + nY) + nZ) (nX + nZ)
    (c + d) e hT hC (by omega) he (by omega) p13 _ hmul.1
  change realize C e (push T C p13 _) = _
  rw [hpush.2, hmul.2, smooth_flat_realization p12 c Γ hΓ,
    smooth_flat_realization p23 d Δ hΔ]

end HodgeLean.Foundations.Motives
