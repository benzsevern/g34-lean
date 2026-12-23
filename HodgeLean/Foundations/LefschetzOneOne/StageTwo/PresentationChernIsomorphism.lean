module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CartierDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames
public import HodgeLean.Foundations.LefschetzOneOne.Sequence

public section

/-! Transport of the specified Chern value along actual module isomorphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified rational Chern map respects isomorphisms of actual analytic line modules.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; the module-isomorphism quotient. -/
theorem rationalChernClass_analyticLine_iso
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (A B : AnalyticLine X) (e : A.module ≅ B.module) :
    rationalChernClass X (framePicardMap X (analyticLineClass X A)) =
      rationalChernClass X (framePicardMap X (analyticLineClass X B)) :=
  congrArg (fun c => rationalChernClass X (framePicardMap X c)) (Quotient.sound ⟨e⟩)

/-- Every analytic representative of a Cartier presentation has the canonical representative's Chern value.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem rationalChernClass_presentation_iso
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsLocallyNoetherian X.left] (P : CartierPresentation X.left) (A : AnalyticLine X)
    (hA : Nonempty ((analytifyModules X).obj (divisorLine P).module ≅ A.module)) :
    rationalChernClass X (framePicardMap X (analyticLineClass X A)) =
      rationalChernClass X (framePicardMap X (analyticLineClass X
        (AnalyticPullback.analytifiedLine X (divisorLine P)))) := by
  obtain ⟨e⟩ := hA
  exact rationalChernClass_analyticLine_iso X A _ e.symm

#print axioms rationalChernClass_analyticLine_iso
#print axioms rationalChernClass_presentation_iso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
