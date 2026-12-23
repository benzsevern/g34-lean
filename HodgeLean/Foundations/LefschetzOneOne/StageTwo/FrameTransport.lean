module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameUnits

@[expose] public section

/-! # Frame coordinates under module isomorphisms

Transport uses restriction of the actual sheaf isomorphism, preserving transition units.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Pull a local frame back along an isomorphism of the underlying analytic modules.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def transportFrame {L M : AnalyticLine X} (h : L.module ≅ M.module)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (e : Frame M U) :
    Frame L U := (SheafOfModules.overFunctor (analyticRing X) U).mapIso h ≪≫ e

example {L M : AnalyticLine X} (h : L.module ≅ M.module)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (e : Frame M U) :
    (transportFrame h e).hom ≫ (transportFrame h e).inv = 𝟙 _ := Iso.hom_inv_id _

/-- Simultaneous transport of the two frames retains their coordinate change.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem frameTransition_transport {L M : AnalyticLine X} (h : L.module ≅ M.module)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (e f : Frame M U) :
    frameTransition (transportFrame h e) (transportFrame h f) = frameTransition e f := by
  apply Iso.ext
  simp [transportFrame, frameTransition]

example {L M : AnalyticLine X} (h : L.module ≅ M.module)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (e f : Frame M U) :
    (frameTransition (transportFrame h e) (transportFrame h f)).hom =
      (frameTransition e f).hom := congrArg Iso.hom (frameTransition_transport h e f)

/-- The holomorphic unit cocycle is invariant under transport by a module isomorphism.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem transitionUnit_transport {L M : AnalyticLine X} (h : L.module ≅ M.module)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (e f : Frame M U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (hW : W ≤ U) :
    transitionUnit (transportFrame h e) (transportFrame h f) W hW =
      transitionUnit e f W hW := by
  apply Units.ext
  change transitionCoefficient (transportFrame h e) (transportFrame h f) W hW =
    transitionCoefficient e f W hW
  unfold transitionCoefficient
  rw [frameTransition_transport]

example {L M : AnalyticLine X} (h : L.module ≅ M.module)
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (e f : Frame M U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (hW : W ≤ U) :
    (transitionUnit (transportFrame h e) (transportFrame h f) W hW).val =
      (transitionUnit e f W hW).val := congrArg Units.val (transitionUnit_transport h e f W hW)

#print axioms transitionUnit_transport

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
