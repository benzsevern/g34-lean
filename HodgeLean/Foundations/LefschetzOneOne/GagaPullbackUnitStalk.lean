module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackStalkMap
public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport
public import HodgeLean.Foundations.LefschetzOneOne.GagaUnitStalk

@[expose] public section

/-! # Normalization of the actual structure-module comparison on stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The canonical structure-module comparison retains its actual adjunction square. -/
theorem analytificationUnit_adjunction_square :
    (SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app
        (SheafOfModules.unit X.left.ringCatSheaf) ≫
      (SheafOfModules.pushforward (analytificationRingMap X)).map
        (trivialAnalyticComparison X).hom =
      SheafOfModules.unitToPushforwardObjUnit (analytificationRingMap X) := by
  change (SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app _ ≫
      (SheafOfModules.pushforward (analytificationRingMap X)).map
        (SheafOfModules.pullbackObjUnitToUnit (analytificationRingMap X)) = _
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (analytificationRingMap X))

/-- The structure-module stalk coordinate of the actual unit map is the actual scalar map. -/
theorem analytificationUnit_stalk_germ (p : AlgebraicGeometry.ComplexPoint X)
    (U : X.left.Opens) (hp : p.underlying ∈ U) (s : Γ(X.left, U)) :
    unitModuleStalkLinearEquiv (analyticRing X).obj p
      (moduleStalkMap (trivialAnalyticComparison X).hom.val p
        (analytificationModuleStalkMap X (Curves.Picard.LineBundles.trivialLine X.left).module p
          (TopCat.Presheaf.germ (Curves.Picard.LineBundles.trivialLine X.left).module.val.presheaf
            U p.underlying hp s))) =
      analytificationScalarStalkMap X p
        (TopCat.Presheaf.germ X.left.ringCatSheaf.obj U p.underlying hp s) := by
  rw [analytificationModuleStalkMap_germ]
  rw [moduleStalkMap_germ (trivialAnalyticComparison X).hom.val p
    ((Opens.map (analyticToZariski X)).obj U) hp
    (((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app
      (Curves.Picard.LineBundles.trivialLine X.left).module).val.app (Opposite.op U) s)]
  change (unitModuleStalkAddIso (analyticRing X).obj p).hom
    (TopCat.Presheaf.germ (PresheafOfModules.unit (analyticRing X).obj).presheaf
      ((Opens.map (analyticToZariski X)).obj U) p hp
      ((trivialAnalyticComparison X).hom.val.app
        (Opposite.op ((Opens.map (analyticToZariski X)).obj U))
        (((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app
          (Curves.Picard.LineBundles.trivialLine X.left).module).val.app (Opposite.op U) s))) = _
  rw [unitModuleStalkAddIso_germ]
  have he := congrArg (fun h ↦ h.val.app (Opposite.op U) s)
    (analytificationUnit_adjunction_square X)
  change (trivialAnalyticComparison X).hom.val.app
      (Opposite.op ((Opens.map (analyticToZariski X)).obj U))
      (((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app
        (Curves.Picard.LineBundles.trivialLine X.left).module).val.app (Opposite.op U) s) =
      regularToHolomorphic X U s at he
  rw [he, analytificationScalarStalkMap_germ]

/-- The actual unit-stalk map has exactly the scalar coordinate of the ringed map. -/
theorem analytificationUnit_stalk_coordinate (p : AlgebraicGeometry.ComplexPoint X)
    (m : (sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).obj
      (Curves.Picard.LineBundles.trivialLine X.left).module) :
    unitModuleStalkLinearEquiv (analyticRing X).obj p
      (moduleStalkMap (trivialAnalyticComparison X).hom.val p
        (analytificationModuleStalkMap X (Curves.Picard.LineBundles.trivialLine X.left).module p m)) =
      analytificationScalarStalkMap X p (unitModuleStalkLinearEquiv X.left.ringCatSheaf.obj p.underlying m) := by
  obtain ⟨U, hp, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat) (X := TopCat.of X.left)
      (Curves.Picard.LineBundles.trivialLine X.left).module.val.presheaf m
  change Γ(X.left, U) at s
  have he := unitModuleStalkAddIso_germ X.left.ringCatSheaf.obj p.underlying U hp s
  exact (analytificationUnit_stalk_germ X p U hp s).trans
    (congrArg (analytificationScalarStalkMap X p) he.symm)

#print axioms analytificationUnit_stalk_coordinate
#print axioms analytificationUnit_stalk_germ
#print axioms analytificationUnit_adjunction_square
end HodgeLean.Foundations.LefschetzOneOne
