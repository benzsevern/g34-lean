module

public import HodgeLean.Foundations.LefschetzOneOne.ModuleDefs

@[expose] public section

/-! # The unit comparison for module analytification

The comparison is the unit of pullback and pushforward along the retained ringed map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Inverse image of analytic opens preserves the covering sieves of the Zariski site.
Source: Serre, GAGA, §2; Mathlib compatiblePreserving_opens_map and coverPreserving_opens_map. -/
instance analyticToZariskiSiteContinuous (X : Over (Spec ↧ℂ)) :
    (TopologicalSpace.Opens.map (analyticToZariski X)).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map (analyticToZariski X))
    (coverPreserving_opens_map (analyticToZariski X))

example : (TopologicalSpace.Opens.map (analyticToZariski Curves.E)).IsContinuous
    (Opens.grothendieckTopology Curves.E.left)
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint Curves.E))) := inferInstance

/-- Pullback of the algebraic structure module is the analytic structure module.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.pullbackObjUnitToUnit. -/
def trivialAnalyticComparison (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (analytifyModules X).obj (Curves.Picard.LineBundles.trivialLine X.left).module ≅
      (trivialAnalyticLine X).module :=
  by
    let F := TopologicalSpace.Opens.map (analyticToZariski X)
    letI : F.Final := ⟨fun U => by
      let t : StructuredArrow U F := .mk (Y := ⊤) (homOfLE le_top)
      have ht : CategoryTheory.Limits.IsTerminal t :=
        { lift := fun _ => StructuredArrow.homMk (homOfLE le_top)
          uniq := by intros; apply StructuredArrow.hom_ext; apply Subsingleton.elim }
      exact isConnected_of_isTerminal _ ht⟩
    exact asIso (SheafOfModules.pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map (analyticToZariski X)) (analytificationRingMap X))

example : ∃ L : Curves.Picard.LineBundles.Line Curves.E.left,
    Nonempty ((analytifyModules Curves.E).obj L.module ≅
      (trivialAnalyticLine Curves.E).module) :=
  ⟨Curves.Picard.LineBundles.trivialLine _, ⟨trivialAnalyticComparison _⟩⟩

end HodgeLean.Foundations.LefschetzOneOne
