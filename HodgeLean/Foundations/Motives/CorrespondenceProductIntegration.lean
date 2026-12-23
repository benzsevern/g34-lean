module

public import HodgeLean.Foundations.Motives.CorrespondenceProductAdjunction
public import HodgeLean.Foundations.Motives.CorrespondenceActionLinear

@[expose] public section

/-! # Product base change for adjoint integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Pullback to a product commutes with integration over its first factor. -/
theorem integration_product_base_change (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (nX nY nZ p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (hq : q ≤ nY) (hd : p = q + nX)
    (a : HQ (gagam_product X Y) (2 * p)) :
    homPullback (X := Y) (Y := gagam_product Y Z)
        (CartesianMonoidalCategory.fst Y Z) (2 * q)
        (gysin (X := gagam_product X Y) (Y := Y)
          (CartesianMonoidalCategory.snd X Y) (nX + nY) nY p q hq (by omega) a) =
      gysin (X := gagam_product (gagam_product X Y) Z) (Y := gagam_product Y Z)
        (a2_p23 X Y Z) ((nX + nY) + nZ) (nY + nZ) p q (by omega) (by omega)
        (homPullback (X := gagam_product X Y) (Y := gagam_product (gagam_product X Y) Z)
          (CartesianMonoidalCategory.fst (gagam_product X Y) Z) (2 * p) a) := by
  symm
  exact integration_prodMap_first
    (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y) Z
    (nX + nY) nY nZ p q
    (correspondence_product_dimension X Y nX nY hX hY) hY hZ hq (by omega) a

end HodgeLean.Foundations.Motives
