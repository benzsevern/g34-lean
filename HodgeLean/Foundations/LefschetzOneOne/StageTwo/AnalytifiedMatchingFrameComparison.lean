module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingPullback
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AlgebraicMatchingFrameOver
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackFrameAdjunction
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CompositeAdjunctionMap
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingCoordinate

/-! Local frame compatibility of the actual evaluated matching pullback map. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The prescribed pullback matching map preserves the actual pulled-back canonical chart frame.
Source: Serre, GAGA, §2; Mathlib Adjunction.leftAdjointCompIso. -/
theorem analytifiedMatchingHom_frame (c : Curves.Picard.LineBundles.Cocycle X.left) (i : c.I) :
    (SheafOfModules.overFunctor (analyticRing X)
        ((TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens i))).map
        (analytifiedMatchingHom X c) ≫ (Matching.frame (analytifiedCocycle X c) i).hom =
      (AnalyticPullback.pullbackFrame (analyticToZariski X) (analytificationRingMap X)
        (c.opens i) (algebraicMatchingFrameOver c i)).hom := by
  letI := AnalytifiedMatchingPullback.matchingPushforwardIsRightAdjoint X
  apply (((SheafOfModules.pullbackPushforwardAdjunction.{0}
    (F := TopologicalSpace.Opens.map (analyticToZariski X)) (analytificationRingMap X)).comp
    (SheafOfModules.overPushforwardOverAdj (R := analyticRing X)
      ((TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens i)))).homEquiv _ _).injective
  erw [comp_homEquiv_map_comp]
  have he := analytifiedMatchingHom_adjunct X c
  erw [he]
  have hf := AnalyticPullback.pullbackFrame_adjunct (analyticToZariski X)
    (analytificationRingMap X) (c.opens i) (algebraicMatchingFrameOver c i)
  erw [hf]
  erw [← Category.assoc]
  apply (Iso.eq_comp_inv ((AnalyticPullback.rightRestrictionIso (analyticToZariski X)
    (analytificationRingMap X) (c.opens i)).app
      (SheafOfModules.unit ((analyticRing X).over
        ((TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens i)))))).2
  ext V s
  change (analyticRing X).obj.map
      (CategoryTheory.Limits.prodComparison
        (TopologicalSpace.Opens.map (analyticToZariski X)) (c.opens i) V.unop).op
      (Matching.coordinate i (prod.fst.le)
        (Matching.restrict (prod.snd.le) (evaluatedMatchingSection X c V.unop s))) =
    (analytificationRingMap X).hom.app (Opposite.op (c.opens i ⨯ V.unop))
      (Curves.Picard.LineBundles.Matching.coordinate i (prod.fst.le)
        (Curves.Picard.LineBundles.Matching.restrict (prod.snd.le) s))
  let F := TopologicalSpace.Opens.map (analyticToZariski X)
  let W : X.left.Opens := c.opens i ⨯ V.unop
  let T : X.left.Opens := V.unop ⊓ c.opens i
  let P := F.obj (c.opens i) ⨯ F.obj V.unop
  let R := (analyticRing X).obj
  let S := X.left.presheaf
  let a : F.obj W ⟶ P := prodComparison F (c.opens i) V.unop
  let b : P ⟶ P ⊓ F.obj (c.opens i) := homOfLE (le_inf le_rfl prod.fst.le)
  let d : P ⊓ F.obj (c.opens i) ⟶ F.obj T := homOfLE (inf_le_inf_right _ prod.snd.le)
  let z := (analytificationRingMap X).hom.app (Opposite.op T) (s.value i)
  let g : W ⟶ T := homOfLE (le_inf prod.snd.le prod.fst.le)
  let b' : W ⟶ W ⊓ c.opens i := homOfLE (le_inf le_rfl prod.fst.le)
  let d' : W ⊓ c.opens i ⟶ T := homOfLE (inf_le_inf_right _ prod.snd.le)
  change R.map a.op (R.map b.op (R.map d.op z)) =
    (analytificationRingMap X).hom.app (Opposite.op W)
      (S.map b'.op (S.map d'.op (s.value i)))
  have hAnalytic : d.op ≫ b.op ≫ a.op = (F.map g).op := Subsingleton.elim _ _
  have hAlgebraic : d'.op ≫ b'.op = g.op := Subsingleton.elim _ _
  have ha := congrArg (fun m => m (R.map d.op z)) (R.map_comp b.op a.op)
  have hb := congrArg (fun m => m z) (R.map_comp d.op (b.op ≫ a.op))
  have hs := congrArg (fun m => m (s.value i)) (S.map_comp d'.op b'.op)
  exact ha.symm.trans (hb.symm.trans
    ((congrArg (fun m => R.map m z) hAnalytic).trans
      ((analytifySection_restrict X g.le (s.value i)).symm.trans
        (congrArg ((analytificationRingMap X).hom.app (Opposite.op W))
          ((congrArg (fun m => S.map m (s.value i)) hAlgebraic.symm).trans hs)))))

#print axioms analytifiedMatchingHom_frame

end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
