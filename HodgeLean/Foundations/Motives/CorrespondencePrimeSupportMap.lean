module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization

@[expose] public section

/-! # Original analytic prime supports under the actual scheme map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Every actual analytic point of the original prime support maps into the
original reduced image-prime support.
Source: Hartshorne, Algebraic Geometry, II.3; Fulton, Intersection Theory, §1.4. -/
theorem prime_cycle_support_maps_into_image (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (z : X.left) :
    ∀ a ∈ a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)),
      Point.map f a ∈ a3b4_cycleSupport Y.hom
        (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)) := by
  rw [prime_cycle_analytic_support, prime_cycle_analytic_support]
  intro a ha
  change a.underlying ∈ closure {z} at ha
  change f.left a.underlying ∈ closure {f.left z}
  exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr ha).map f.left.continuous)

end HodgeLean.Foundations.Motives
