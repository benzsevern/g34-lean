module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtensionTransportLifts

@[expose] public section

/-! # Existence and independence of frame-prescribed extensions

The construction retains the actual local lift differences before taking an Ext¹ class.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Glue the split extensions along the actual frame coordinate changes.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem frameExtension_exists_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : AnalyticLine X) :
    Nonempty (FrameExtension L) := by
  exact ⟨SplitFrame.extension L⟩

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L : AnalyticLine X} (F : FrameExtension L) : F.inclusion ≫ F.projection = 0 := F.zero

/-- Refining frame covers and transporting a module isomorphism retain the extension class.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem frameExtension_class_invariant_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {L M : AnalyticLine X}
    (F : FrameExtension L) (G : FrameExtension M) (h : Nonempty (L.module ≅ M.module)) :
    F.picardClass = G.picardClass := by
  obtain ⟨e⟩ := h
  exact (SplitFrame.picardClass_eq_same_line F (SplitFrame.transportedExtension G e)).trans
    (SplitFrame.transportedExtension_picardClass G e)

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L : AnalyticLine X} (F : FrameExtension L) (G : FrameExtension L)
    (m : F.middle ⟶ G.middle) (hi : F.inclusion ≫ m = G.inclusion)
    (hp : m ≫ G.projection = F.projection) : F.picardClass = G.picardClass :=
  F.picardClass_eq_of_map G m hi hp

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
