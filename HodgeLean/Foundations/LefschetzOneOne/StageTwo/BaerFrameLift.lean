module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticBaerSequence
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftHomChange

/-! Local generators of the Baer extension determined by two actual frames. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
open SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L M : AnalyticLine X} (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))

/-- Two actual frame generators have equal integer images and hence lift to the fiber product.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def pairLiftHom (e : Frame L U) (f : Frame M U) :
    (Sheaf.freeAbelianSheaf (site X)).obj U ⟶
      pullback (extension L).projection (extension M).projection :=
  pullback.lift (openFrameLiftHom U (extension L) e) (openFrameLiftHom U (extension M) f)
    (by rw [openFrameLiftHom_projection, openFrameLiftHom_projection])

/-- The pair of frame generators maps into the actual pushout defining their Baer extension.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def liftHom (e : Frame L U) (f : Frame M U) :
    (Sheaf.freeAbelianSheaf (site X)).obj U ⟶ (analyticBaerSequence L M).X₂ :=
  pairLiftHom U e f ≫ pushout.inl _ _

/-- The actual Baer generator has the fixed integer-generator image.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem liftHom_projection (e : Frame L U) (f : Frame M U) :
    liftHom U e f ≫ (analyticBaerSequence L M).g = integerOpenGenerator U := by
  let T := extensionFiberProduct (extension L).inclusion (extension L).projection
    (extension L).zero (extension M).inclusion (extension M).projection (extension M).zero
  let k : T.X₁ ⟶ (analyticBaerSequence L M).X₁ := biprod.fst + biprod.snd
  have hp : pushout.inl T.f k ≫ pushout.desc T.g 0 (by simp only [T.zero, comp_zero]) = T.g :=
    pushout.inl_desc _ _ _
  change ((pairLiftHom U e f) ≫ pushout.inl T.f k) ≫
    pushout.desc T.g 0 _ = integerOpenGenerator U
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => pairLiftHom U e f ≫ t) hp).trans ?_)
  change pairLiftHom U e f ≫ (pullback.fst _ _ ≫ (extension L).projection) = integerOpenGenerator U
  unfold pairLiftHom
  exact (pullback.lift_fst_assoc _ _ _ _).trans (openFrameLiftHom_projection U (extension L) e)

#print axioms liftHom_projection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.BaerFrames
