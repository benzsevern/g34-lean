module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PicardDefs

@[expose] public section

/-! # Local frames and their transition automorphisms

Restriction uses the actual module sheaves on analytic opens.
-/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A frame on an analytic open is an isomorphism with its structure module.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
abbrev Frame (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :=
  L.module.over U ≅ SheafOfModules.unit ((analyticRing X).over U)

example (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    Frame (trivialAnalyticLine X) U := Iso.refl _

/-- Choose a frame neighbourhood from the line's local triviality certificate.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def frameOpen (L : AnalyticLine X) (x : ComplexPoint X) :
    TopologicalSpace.Opens (TopCat.of (ComplexPoint X)) := (L.trivial x).choose

example (L : AnalyticLine X) (x : ComplexPoint X) : x ∈ frameOpen L x :=
  (L.trivial x).choose_spec.1

/-- The chosen frame is an isomorphism of the given module, rather than abstract coordinates.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def chosenFrame (L : AnalyticLine X) (x : ComplexPoint X) : Frame L (frameOpen L x) :=
  (L.trivial x).choose_spec.2.some

example (L : AnalyticLine X) (x : ComplexPoint X) :
    (chosenFrame L x).hom ≫ (chosenFrame L x).inv = 𝟙 _ := Iso.hom_inv_id _

/-- Restrict a local frame using the module restriction comparison.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def restrictFrame {L : AnalyticLine X}
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (f : V ⟶ U) (e : Frame L U) : Frame L V :=
  ((SheafOfModules.overFunctorMap (analyticRing X) f).app L.module).symm ≪≫
    (SheafOfModules.overMap (analyticRing X) f).mapIso e ≪≫
      SheafOfModules.overMapUnitIso f

example {L : AnalyticLine X}
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (f : V ⟶ U) (e : Frame L U) :
    (restrictFrame f e).hom ≫ (restrictFrame f e).inv = 𝟙 _ := Iso.hom_inv_id _

/-- Change from the first frame's coordinates to the second frame's coordinates.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def frameTransition {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U) :
    SheafOfModules.unit ((analyticRing X).over U) ≅
      SheafOfModules.unit ((analyticRing X).over U) := e.symm ≪≫ f

example {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f g : Frame L U) :
    (frameTransition e f).hom ≫ (frameTransition f g).hom =
      (frameTransition e g).hom := by
  simp [frameTransition]

/-- The transition coefficient on a subordinate open evaluates coordinate change on one.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def transitionCoefficient {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    (analyticRing X).obj.obj (Opposite.op W) :=
  (frameTransition e f).hom.val.app (Opposite.op (Over.mk (homOfLE h)))
    (1 : (analyticRing X).obj.obj (Opposite.op W))

example {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    transitionCoefficient e e W h = 1 := by
  simp [transitionCoefficient, frameTransition]
  rfl

namespace Frames
end Frames
open Frames

theorem Frames.frameTransition_recovers_frame {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U) : e.hom ≫ (frameTransition e f).hom = f.hom := by
  simp [frameTransition]

namespace Frames
end Frames
open Frames

theorem Frames.frameTransition_detects_change {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U) (h : e.hom ≠ f.hom) :
    (frameTransition e f).hom ≠ 𝟙 _ := by
  intro he
  apply h
  have hr := frameTransition_recovers_frame e f
  rwa [he, Category.comp_id] at hr

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
