module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphIntegrationUnit
public import HodgeLean.Foundations.Motives.CorrespondenceGraphCylinderClassDegree
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationProjection

@[expose] public section

/-! # Actual graph integration on every original prime class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original adjoint graph integration carries every actual source prime
class to its literal coefficient-one graph image class.
Source: Fulton, Intersection Theory, §§8.3 and 19.1. -/
theorem graph_prime_integration (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY) (hp : p ≤ nX)
    (f : X ⟶ Y) (z : X.left) (hz : Order.coheight z = p) :
    gysin (a2_graph f) nX (nY + nX) p (p + nY) (by omega) (by omega)
      (cycleComponentSheafClass X z hz) =
      ccm3_cycleClass (gagam_product X Y) (p + nY)
        (Function.locallyFinsuppWithin.single ((a2_graph f).left z) (1 : ℚ)) := by
  let P := gagam_product X Y
  let G := a2_graph f
  let F : P ⟶ X := CartesianMonoidalCategory.fst X Y
  let a := cycleComponentSheafClass X z hz
  have hP : dim P.left = nY + nX := by
    simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY
  have hGF : G ≫ F = 𝟙 X := CartesianMonoidalCategory.lift_fst _ _
  have hcomp : homPullback G (2 * p) (homPullback F (2 * p) a) = a := by
    have h := congrArg (fun L => L a) (spec_homPullback_comp G F (2 * p))
    rw [hGF, spec_homPullback_id, LinearMap.id_apply, LinearMap.comp_apply] at h
    exact h.symm
  have hu : (cupProductOf P).cup (by omega) (homPullback F (2 * p) a)
      (gysin G nX (nY + nX) 0 nY (by omega) (by omega) (cupUnit X)) =
      gysin G nX (nY + nX) p (p + nY) (by omega) (by omega) a := by
    have h := cup_integration_unit G nX (nY + nX) nY p hP (by omega) rfl
      (homPullback F (2 * p) a)
    rw [hcomp] at h
    exact h
  have hg : ccm3_cycleClass P nY (a2_graphCorr f) =
      gysin G nX (nY + nX) 0 nY (by omega) (by omega) (cupUnit X) :=
    graph_cycleClass_eq_integration_unit X Y nX nY hX hY f
  change gysin G nX (nY + nX) p (p + nY) (by omega) (by omega) a =
    ccm3_cycleClass P (p + nY) (Function.locallyFinsuppWithin.single (G.left z) (1 : ℚ))
  rw [← hu, ← hg, even_cup_comm P p nY (p + nY) rfl]
  exact (graph_cylinder_cycleClass_indexed X Y nX nY hX hY f p z hz (p + nY) (by omega)).symm

end HodgeLean.Foundations.Motives
