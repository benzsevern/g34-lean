module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrameLift

/-! Restriction of actual frame-pair generators in the Baer extension. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L M : AnalyticLine X}

/-- The actual free generator of a pair of frames restricts to the generator of the restricted pair.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem liftHom_restrict
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e : Frame L V) (f : Frame M V) (h : U ≤ V) :
    (Sheaf.freeAbelianSheaf (site X)).map (homOfLE h) ≫ liftHom V e f =
      liftHom U (restrictFrame (homOfLE h) e) (restrictFrame (homOfLE h) f) := by
  have hp : (Sheaf.freeAbelianSheaf (site X)).map (homOfLE h) ≫ pairLiftHom V e f =
      pairLiftHom U (restrictFrame (homOfLE h) e) (restrictFrame (homOfLE h) f) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pairLiftHom, pullback.lift_fst]
      exact openFrameLiftHom_restrict (extension L) e h
    · simp only [Category.assoc, pairLiftHom, pullback.lift_snd]
      exact openFrameLiftHom_restrict (extension M) f h
  change _ ≫ (pairLiftHom V e f ≫ pushout.inl _ _) =
    pairLiftHom U (restrictFrame (homOfLE h) e) (restrictFrame (homOfLE h) f) ≫ pushout.inl _ _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pushout.inl _ _) hp)

#print axioms liftHom_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
