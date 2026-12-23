module

public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyTensorLines
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorFaithfulness
public import HodgeLean.Foundations.LefschetzOneOne.GagaHomSectionEquivalence
public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyGlobalSections
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames

@[expose] public section

/-! # Lifting actual line arrows through their tensor-dual Hom sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The actual tensor with an analytified algebraic line detects arbitrary analytic arrows. -/
theorem analytifiedTensorMap_right_injective (P : Line X.left)
    {A B : SheafOfModules (analyticRing X)} :
    Function.Injective (fun a : A ⟶ B ↦
      RingedTensor.map a (𝟙 ((analytifyModules X).obj P.module))) :=
  RingedTensor.map_right_injective_of_localFrames (R := analyticCommRing X)
    ((analytifyModules X).obj P.module) (StageTwo.AnalyticPullback.analytifiedLine X P).trivial

/-- The actual tensor comparison and global Hom-section reconstruction lift every analytic line arrow. -/
theorem lineMap_lift_from_actual_homSections (M N : Line X.left)
    (h : Function.Surjective (analytifyGlobalSection X (algebraicHomLine M N).module)) :
    Function.Surjective (fun f : M.module ⟶ N.module ↦ (analytifyModules X).map f) := by
  intro a
  let F := analytifyModules X
  let cM := analytifyTensorIso X M M.dual
  let cN := analytifyTensorIso X N M.dual
  let u := trivialAnalyticComparison X
  let sA : SheafOfModules.unit (analyticRing X) ⟶ F.obj (algebraicHomLine M N).module :=
    u.inv ≫ F.map M.contraction.inv ≫ cM.hom ≫
      RingedTensor.map a (𝟙 (F.obj M.dual.module)) ≫ cN.inv
  obtain ⟨s, hs⟩ := h (globalSectionMorphEquiv (analyticRing X)
    (F.obj (algebraicHomLine M N).module) sA)
  obtain ⟨f, hf⟩ := algebraicHomGlobalSection_surjective M N s
  refine ⟨f, ?_⟩
  have hfsec : globalSectionMorph X.left.ringCatSheaf (algebraicHomLine M N).module s =
      algebraicHomSectionMorph M N f := by
    rw [← hf]
    exact (globalSectionMorphEquiv X.left.ringCatSheaf
      (algebraicHomLine M N).module).symm_apply_apply _
  have he := (globalSectionMorphEquiv (analyticRing X)
    (F.obj (algebraicHomLine M N).module)).injective hs
  change u.inv ≫ F.map (globalSectionMorph X.left.ringCatSheaf
    (algebraicHomLine M N).module s) = sA at he
  rw [hfsec] at he
  change u.inv ≫ F.map (M.contraction.inv ≫ tensorMap f (𝟙 M.dual.module)) = sA at he
  dsimp only [sA] at he
  simp only [Functor.map_comp, Category.assoc] at he
  have he' := (cancel_epi (F.map M.contraction.inv)).mp ((cancel_epi u.inv).mp he)
  have ht := congrArg (fun k ↦ k ≫ cN.hom) he'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at ht
  change F.map (tensorMap f (𝟙 M.dual.module)) ≫ analytifyTensorHom X N.module M.dual.module =
    analytifyTensorHom X M.module M.dual.module ≫ RingedTensor.map a (𝟙 (F.obj M.dual.module)) at ht
  rw [analytifyTensorHom_naturality, CategoryTheory.Functor.map_id] at ht
  have hm := (cancel_epi (analytifyTensorIso X M M.dual).hom).mp ht
  exact analytifiedTensorMap_right_injective X M.dual hm

#print axioms analytifiedTensorMap_right_injective
#print axioms lineMap_lift_from_actual_homSections
end HodgeLean.Foundations.LefschetzOneOne
