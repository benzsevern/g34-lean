module

public import HodgeLean.Foundations.LefschetzOneOne.Sequence
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs
public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
import HodgeLean.Foundations.Library.Families.FlatLineCoordinates
import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversion
import HodgeLean.Foundations.Library.Families.TrivialCocycleProofs

/-! # Proofs for symmetric flat lines -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SymmetricFlatLine

theorem analyticUnit_of_integralChernClass_zero_of_fixedLineAction_eq_refl_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left)
    (ιL : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hchern : integralChernClass X
      (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0)
    (hsign : ∀ (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
      fixedLineAction L ι[X].left p.left hp ιL = Iso.refl _) :
    Nonempty ((AnalyticPullback.analytifiedLine X L).module ≅ (trivialAnalyticLine X).module) := by
  let u := markedUniformization X
  obtain ⟨χ, hunitary, ⟨coords⟩⟩ :=
    FlatLineCoordinates.exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero
      X L u hchern
  have hzero : η[X].left ≫ ι[X].left = η[X].left :=
    congrArg Over.Hom.left (GrpObj.one_inv (G := X))
  obtain ⟨a, ha, _, ha0, hshift, _, hfibre⟩ :=
    exists_inversionMultiplier X L ιL ⟨hzero, hsign η[X] hzero⟩ χ coords
  have htrivial : ∀ l, χ l = 1 :=
    (inversionMultiplier_eq_char_and_fixedLineAction_iff X L ιL χ hunitary
      a ha ha0 hshift hfibre).2.mp hsign
  have hfactor : (fun l _ ↦ χ l) = (fun (_ : Fin u.rank → ℤ)
      (_ : HodgeLean.Foundations.Program.b5_V (Fin u.rank → ℤ) u.filtration) ↦ 1) :=
    funext fun l ↦ funext fun _ ↦ htrivial l
  rw [hfactor] at coords
  exact TrivialCocycleProofs.analyticUnit_of_one_cocycle L u coords

#print axioms analyticUnit_of_integralChernClass_zero_of_fixedLineAction_eq_refl_aux

end HodgeLean.Foundations.Library.Families.SymmetricFlatLine
