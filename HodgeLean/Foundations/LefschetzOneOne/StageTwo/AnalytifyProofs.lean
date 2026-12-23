module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.Principal
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PicardDefs
public import HodgeLean.Foundations.LefschetzOneOne.Converse

@[expose] public section

/-! # Analytification of algebraic invertible modules

The interface retains the fixed analytic sheaves, module functor and coefficient maps.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed ringed-space pullback of an algebraic line is analytically invertible.
Source: Serre, GAGA, §2, the functor F ↦ Fʰ; Stacks Project, Tag 01CR. -/
theorem analytifyLine_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) :
    ∃ A : AnalyticLine X, Nonempty ((analytifyModules X).obj L.module ≅ A.module) := by
  exact ⟨AnalyticPullback.analytifiedLine X L, ⟨Iso.refl _⟩⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : ∃ A : AnalyticLine X,
    Nonempty ((analytifyModules X).obj (trivialLine X.left).module ≅ A.module) :=
  ⟨trivialAnalyticLine X, ⟨trivialAnalyticComparison X⟩⟩

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
