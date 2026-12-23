module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestrictionMaps
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackFrameSectionCoordinates

@[expose] public section

/-! Actual section morphisms and their coordinates on inverse-image analytic opens. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
universe u
variable {T S : TopCat.{u}}
variable (f : T ⟶ S)
variable {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
variable (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
variable (U : TopologicalSpace.Opens S) {M : SheafOfModules.{u} A}

/-- Pull back an actual section on an open, retaining the actual module restriction comparison.
Source: Serre, GAGA, §2, pullback on ringed spaces. -/
def pullbackSectionOver (m : SheafOfModules.unit (A.over U) ⟶ M.over U) :
    SheafOfModules.unit (B.over ((TopologicalSpace.Opens.map f).obj U)) ⟶
      ((SheafOfModules.pullback.{u} φ).obj M).over ((TopologicalSpace.Opens.map f).obj U) :=
  pullbackSectionHom (overRingMap f φ U) m ≫ ((pullbackOverIso f φ U).app M).inv

/-- The actual restriction comparison cancels in the section's actual pulled-back frame coordinate.
Source: Serre, GAGA, §2, functoriality of pullback. -/
theorem pullbackSectionOver_frame (m : SheafOfModules.unit (A.over U) ⟶ M.over U)
    (e : M.over U ≅ SheafOfModules.unit (A.over U)) :
    pullbackSectionOver f φ U m ≫ (pullbackFrame f φ U e).hom =
      pullbackSectionHom (overRingMap f φ U) m ≫
        (pullbackModuleFrame (overRingMap f φ U) e).hom := by
  simp only [pullbackSectionOver, pullbackFrame, pullbackModuleFrame,
    Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, overPullbackUnitIso]

/-- The actual pulled-back section coordinate on every inverse-image subordinate open is its literal ring-map image.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.unitToPushforwardObjUnit_val_app_apply. -/
theorem pullbackSectionOver_coordinate (m : SheafOfModules.unit (A.over U) ⟶ M.over U)
    (e : M.over U ≅ SheafOfModules.unit (A.over U)) (V : Over U) :
    (pullbackSectionOver f φ U m ≫ (pullbackFrame f φ U e).hom).val.app
        (Opposite.op ((Over.post (TopologicalSpace.Opens.map f)).obj V))
        (1 : (B.over ((TopologicalSpace.Opens.map f).obj U)).obj.obj
          (Opposite.op ((Over.post (TopologicalSpace.Opens.map f)).obj V))) =
      (overRingMap f φ U).hom.app (Opposite.op V)
        ((m ≫ e.hom).val.app (Opposite.op V) (1 : (A.over U).obj.obj (Opposite.op V))) := by
  rw [pullbackSectionOver_frame]
  exact pullbackSectionHom_coordinate (overRingMap f φ U) m e V

#print axioms pullbackSectionOver_frame
#print axioms pullbackSectionOver_coordinate
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
