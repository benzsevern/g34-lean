module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RestrictionUnitAdjunction
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AdjointRestrictionComparison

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

/-- The actual pullback comparison preserves the canonical structure module morphism.
Source: Serre, GAGA, §2; Mathlib Adjunction.leftAdjointCompIso. -/
theorem pullbackOverIso_unit :
    ((pullbackOverIso f φ U).app (SheafOfModules.unit A)).hom ≫
        (overPullbackUnitIso f φ U).hom =
      (SheafOfModules.overFunctor B ((TopologicalSpace.Opens.map f).obj U)).map
        (SheafOfModules.pullbackObjUnitToUnit φ) := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ).comp
    (SheafOfModules.overPushforwardOverAdj (R := B)
      ((TopologicalSpace.Opens.map f).obj U))).homEquiv _ _ |>.injective
  change _ = _
  dsimp only [pullbackOverIso]
  erw [leftAdjointCompIso_homEquiv]
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
  change
    (SheafOfModules.overPushforwardOverAdj (R := A) U).homEquiv _ _
      ((SheafOfModules.pullbackPushforwardAdjunction (overRingMap f φ U)).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit (overRingMap f φ U))) ≫
      (rightRestrictionIso f φ U).inv.app
        (SheafOfModules.unit (B.over ((TopologicalSpace.Opens.map f).obj U))) =
    (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
      ((SheafOfModules.overPushforwardOverAdj (R := B)
        ((TopologicalSpace.Opens.map f).obj U)).homEquiv _ _
          ((SheafOfModules.overFunctor B ((TopologicalSpace.Opens.map f).obj U)).map
            (SheafOfModules.pullbackObjUnitToUnit φ)))
  dsimp only [SheafOfModules.pullbackObjUnitToUnit]
  erw [Equiv.apply_symm_apply]
  have hr :
      (SheafOfModules.overPushforwardOverAdj (R := B)
        ((TopologicalSpace.Opens.map f).obj U)).homEquiv _ _
          ((SheafOfModules.overFunctor B ((TopologicalSpace.Opens.map f).obj U)).map
            (SheafOfModules.pullbackObjUnitToUnit φ)) =
      SheafOfModules.pullbackObjUnitToUnit φ ≫
        (SheafOfModules.overPushforwardOverAdj (R := B)
          ((TopologicalSpace.Opens.map f).obj U)).unit.app (SheafOfModules.unit B) := by
    exact ((SheafOfModules.overPushforwardOverAdj (R := B)
      ((TopologicalSpace.Opens.map f).obj U)).unit.naturality
        (SheafOfModules.pullbackObjUnitToUnit φ)).symm
  erw [hr, Adjunction.homEquiv_naturality_right]
  dsimp only [SheafOfModules.pullbackObjUnitToUnit]
  erw [Equiv.apply_symm_apply]
  erw [Adjunction.homEquiv_unit, overAdjunction_unit_structure,
    overAdjunction_unit_structure]
  apply (Iso.comp_inv_eq ((rightRestrictionIso f φ U).app
    (SheafOfModules.unit (B.over ((TopologicalSpace.Opens.map f).obj U))))).2
  ext V x
  change (φ.hom.app (Opposite.op (U ⨯ V.unop)))
      ((A.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op) 1) =
    (B.obj.map (prodComparison (TopologicalSpace.Opens.map f) U V.unop).op)
      ((B.obj.map (prod.snd : (TopologicalSpace.Opens.map f).obj U ⨯
        (TopologicalSpace.Opens.map f).obj V.unop ⟶
        (TopologicalSpace.Opens.map f).obj V.unop).op) ((φ.hom.app V) 1))
  simp only [map_one]

#print axioms pullbackOverIso_unit
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
