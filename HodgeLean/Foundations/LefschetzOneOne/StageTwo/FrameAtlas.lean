module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameUnits

@[expose] public section

/-! # Transition coordinates on the chosen frame cover

Each coefficient is defined on an actual common subordinate analytic open.
-/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Compare the chosen local frames after restriction to a common analytic open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def atlasTransition (L : AnalyticLine X) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) :
    ((analyticRing X).obj.obj (Opposite.op W))ˣ :=
  transitionUnit (restrictFrame (homOfLE hx) (chosenFrame L x))
    (restrictFrame (homOfLE hy) (chosenFrame L y)) W le_rfl

example (L : AnalyticLine X) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) :
    (atlasTransition L x y W hx hy).val * (atlasTransition L x y W hx hy).inv = 1 :=
  (atlasTransition L x y W hx hy).val_inv

/-- The chosen analytic frame cover has the multiplicative triple-overlap identity.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem atlasTransition_comp (L : AnalyticLine X) (x y z : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) (hz : W ≤ frameOpen L z) :
    atlasTransition L x y W hx hy * atlasTransition L y z W hy hz =
      atlasTransition L x z W hx hz :=
  transitionUnit_comp _ _ _ W le_rfl

example (L : AnalyticLine X) (x : ComplexPoint X) :
    ∃ U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)), x ∈ U ∧ Nonempty (Frame L U) :=
  ⟨frameOpen L x, (L.trivial x).choose_spec.1, ⟨chosenFrame L x⟩⟩

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
