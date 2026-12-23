module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrameLift

/-! Actual frame-change differences in the common extension and its Baer pushout. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L M : AnalyticLine X} (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))

/-- The common extension for the two prescribed frame sequences before adding their kernels.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
abbrev pairSequence (L M : AnalyticLine X) :=
  extensionFiberProduct (extension L).inclusion (extension L).projection (extension L).zero
    (extension M).inclusion (extension M).projection (extension M).zero

/-- Changing two actual frames changes the paired generator by the two actual kernel coordinates.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem pairLiftHom_sub (e e' : Frame L U) (f f' : Frame M U) :
    pairLiftHom U e f - pairLiftHom U e' f' =
      biprod.lift (openFrameChangeHom U e e') (openFrameChangeHom U f f') ≫
        (pairSequence L M).f := by
  apply pullback.hom_ext
  · simp only [Preadditive.sub_comp, pairLiftHom, pullback.lift_fst,
      pairSequence, extensionFiberProduct, Category.assoc, biprod.lift_fst_assoc]
    exact openFrameLiftHom_sub U (extension L) e e'
  · simp only [Preadditive.sub_comp, pairLiftHom, pullback.lift_snd,
      pairSequence, extensionFiberProduct, Category.assoc, biprod.lift_snd_assoc]
    exact openFrameLiftHom_sub U (extension M) f f'

/-- The pushout adds the actual two frame-change coordinates, with their original signs.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem liftHom_sub (e e' : Frame L U) (f f' : Frame M U) :
    liftHom U e f - liftHom U e' f' =
      (openFrameChangeHom U e e' + openFrameChangeHom U f f') ≫
        (analyticBaerSequence L M).f := by
  let a := openFrameChangeHom U e e'
  let b := openFrameChangeHom U f f'
  change pairLiftHom U e f ≫ pushout.inl (pairSequence L M).f (biprod.fst + biprod.snd) -
      pairLiftHom U e' f' ≫ pushout.inl (pairSequence L M).f (biprod.fst + biprod.snd) =
    (a + b) ≫ pushout.inr (pairSequence L M).f (biprod.fst + biprod.snd)
  let S := pairSequence L M
  let k : S.X₁ ⟶ (analyticBaerSequence L M).X₁ := biprod.fst + biprod.snd
  let ι := pushout.inl S.f k
  let κ := pushout.inr S.f k
  change pairLiftHom U e f ≫ ι - pairLiftHom U e' f' ≫ ι = (a + b) ≫ κ
  refine (Preadditive.sub_comp _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ι) (pairLiftHom_sub U e e' f f')).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => biprod.lift a b ≫ t)
    (pushout.condition (f := S.f) (g := k))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  apply congrArg (· ≫ κ)
  change biprod.lift a b ≫ (biprod.fst + biprod.snd) = a + b
  simp only [Preadditive.comp_add, biprod.lift_fst, biprod.lift_snd]

#print axioms pairLiftHom_sub
#print axioms liftHom_sub
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
