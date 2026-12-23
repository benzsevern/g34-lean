module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentClassIso
public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # Trace normalization under an actual algebraic isomorphism
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pullback by an isomorphism preserves the retained point-normalized top
trace.
Source: Fulton, Intersection Theory, §19.1. -/
theorem trace_homPullback_iso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (n : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hY : TopologicalSpace.dim Y.left = n)
    (a : HQ Y (2 * n)) : trace X n (homPullback f (2 * n) a) = trace Y n a := by
  let t := (trace X n).comp (homPullback f (2 * n))
  have ht : t = trace Y n := by
    apply eq_trace_of_point_normalization Y n hY t
    intro y hy
    letI : IsIso (inv f).left := by
      change IsIso ((Over.forget (Spec ↧ℂ)).map (inv f))
      infer_instance
    have hz : Order.coheight ((inv f).left y) = n :=
      (coheight_eq_of_isOpenImmersion (inv f).left).trans hy
    have he := component_class_iso_inverse (inv f) n y hy hz
    rw [IsIso.inv_inv] at he
    change trace X n (homPullback f (2 * n) (cycleComponentSheafClass Y y hy)) = 1
    rw [he]
    exact trace_point_normalization X n hX _ hz
  exact LinearMap.congr_fun ht a

#print axioms trace_homPullback_iso
end HodgeLean.Foundations.Motives
