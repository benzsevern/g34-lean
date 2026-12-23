module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackRestrictionUnit
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifySectionCoordinates

@[expose] public section

/-! Compatibility of the actual structure module maps with inverse-image restriction. -/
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
variable (U : TopologicalSpace.Opens S)

/-- Local pullback of a restricted section is restriction of its actual global pullback.
Source: Serre, GAGA, §2, functoriality of inverse image on ringed spaces. -/
theorem pullbackSectionOver_restrict {M : SheafOfModules.{u} A}
    (m : SheafOfModules.unit A ⟶ M) :
    pullbackSectionOver f φ U ((SheafOfModules.overFunctor A U).map m) =
      (SheafOfModules.overFunctor B ((TopologicalSpace.Opens.map f).obj U)).map
        (pullbackSectionHom φ m) := by
  let e := (pullbackOverIso f φ U).app (SheafOfModules.unit A)
  let l := overPullbackUnitIso f φ U
  let g := asIso (SheafOfModules.pullbackObjUnitToUnit φ)
  let O := SheafOfModules.overFunctor B ((TopologicalSpace.Opens.map f).obj U)
  have hu : l.hom ≫ O.map g.inv = e.inv := by
    apply (Iso.hom_comp_eq_id e).mp
    rw [← Category.assoc]
    change (((pullbackOverIso f φ U).app (SheafOfModules.unit A)).hom ≫
      (overPullbackUnitIso f φ U).hom) ≫ O.map g.inv = 𝟙 _
    erw [pullbackOverIso_unit]
    change O.map g.hom ≫ O.map g.inv = 𝟙 _
    rw [← O.map_comp, g.hom_inv_id, O.map_id]
  change l.inv ≫
    ((SheafOfModules.pullback (overRingMap f φ U)).map
      ((SheafOfModules.overFunctor A U).map m) ≫
        ((pullbackOverIso f φ U).app M).inv) =
      O.map (g.inv ≫ (SheafOfModules.pullback φ).map m)
  apply (Iso.inv_comp_eq l).2
  rw [Functor.map_comp, ← Category.assoc, hu]
  exact (pullbackOverIso f φ U).inv.naturality m

#print axioms pullbackSectionOver_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
