module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardProofs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyProofs

@[expose] public section

/-! # The specified transition-class map

The map uses the negative Ext¹ class for the first-minus-second lift convention.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified transition class of an analytic module-isomorphism class.
The minus sign translates first-minus-second lifts to the boundary order.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def framePicardMap (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : AnalyticLineClasses X → analyticPicard X :=
  Quotient.lift (fun L ↦ -(Classical.choice (frameExtension_exists_aux L)).picardClass)
    (fun _ _ h ↦ congrArg Neg.neg (frameExtension_class_invariant_aux _ _ h))

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : AnalyticLine X) : framePicardMap X (analyticLineClass X L) =
      -(Classical.choice (frameExtension_exists_aux L)).picardClass := rfl

/-- Analytify the actual algebraic module, then take its specified frame transition class.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def analytifiedPicardClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) : analyticPicard X :=
  framePicardMap X (analyticLineClass X (analytifyLine_aux X L).choose)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) : analytifiedPicardClass X L =
      framePicardMap X (analyticLineClass X (analytifyLine_aux X L).choose) := rfl

/-- Any actual analytic representative of module analytification gives the specified class.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem framePicardMap_analytification (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) (A : AnalyticLine X)
    (h : Nonempty ((analytifyModules X).obj L.module ≅ A.module)) :
    framePicardMap X (analyticLineClass X A) = analytifiedPicardClass X L := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := (analytifyLine_aux X L).choose_spec
  apply congrArg (framePicardMap X)
  exact Quotient.sound ⟨e.symm ≪≫ f⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    Nonempty ((analytifyModules X).obj (trivialLine X.left).module ≅
      (trivialAnalyticLine X).module) := ⟨trivialAnalyticComparison X⟩

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
