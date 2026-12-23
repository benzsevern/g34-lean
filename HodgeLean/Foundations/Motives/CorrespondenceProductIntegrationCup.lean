module

public import HodgeLean.Foundations.Motives.CorrespondenceProductIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationProjection

@[expose] public section

/-! # Product base change with an additional cup factor
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- A class from the target product can be multiplied before projection integration. -/
theorem integration_product_cup (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (nX nY nZ p q d : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (hq : q ≤ nY) (hd : p = q + nX) (hqd : q + d ≤ nY + nZ)
    (a : HQ (gagam_product X Y) (2 * p)) (b : HQ (gagam_product Y Z) (2 * d)) :
    (cupProductOf (gagam_product Y Z)).cup (by omega)
      (homPullback (X := Y) (Y := gagam_product Y Z) (CartesianMonoidalCategory.fst Y Z) (2 * q)
        (gysin (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y)
          (nX + nY) nY p q hq (by omega) a)) b =
    gysin (X := gagam_product (gagam_product X Y) Z) (Y := gagam_product Y Z)
      (a2_p23 X Y Z) ((nX + nY) + nZ) (nY + nZ) (p + d) (q + d) hqd (by omega)
      ((cupProductOf (gagam_product (gagam_product X Y) Z)).cup (by omega)
        (homPullback (X := gagam_product X Y) (Y := gagam_product (gagam_product X Y) Z)
          (CartesianMonoidalCategory.fst (gagam_product X Y) Z) (2 * p) a)
        (homPullback (X := gagam_product Y Z) (Y := gagam_product (gagam_product X Y) Z)
          (a2_p23 X Y Z) (2 * d) b)) := by
  have hbase := integration_product_base_change X Y Z nX nY nZ p q hX hY hZ hq hd a
  have hp := integration_cup_pullback_indexed
    (X := gagam_product (gagam_product X Y) Z) (Y := gagam_product Y Z)
    (a2_p23 X Y Z) ((nX + nY) + nZ) (nY + nZ)
    p q d (p + d) (q + d) (correspondence_product_dimension Y Z nY nZ hY hZ)
    rfl rfl hqd (by omega)
    (homPullback (X := gagam_product X Y) (Y := gagam_product (gagam_product X Y) Z)
      (CartesianMonoidalCategory.fst (gagam_product X Y) Z) (2 * p) a) b
  exact (congrArg (fun z : HQ (gagam_product Y Z) (2 * q) =>
    (cupProductOf (gagam_product Y Z)).cup (k := 2 * (q + d)) (by omega) z b) hbase).trans hp.symm

end HodgeLean.Foundations.Motives
