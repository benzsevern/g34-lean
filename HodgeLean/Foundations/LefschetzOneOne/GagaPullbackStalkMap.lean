module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedStalkMap
public import HodgeLean.Foundations.LefschetzOneOne.ModuleDefs

@[expose] public section

/-! # The actual analytification adjunction on module stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

local instance analytificationStalkSiteContinuous : (Opens.map (analyticToZariski X)).IsContinuous
    (Opens.grothendieckTopology X.left)
    (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint X))) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map (analyticToZariski X))
    (coverPreserving_opens_map (analyticToZariski X))

/-- The actual regular-to-holomorphic ring map on scalar stalks. -/
def analytificationScalarStalkMap (p : AlgebraicGeometry.ComplexPoint X) :
    TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left) X.left.ringCatSheaf.obj
      p.underlying →+*
    TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of (AlgebraicGeometry.ComplexPoint X))
      (analyticRing X).obj p :=
  ringedScalarStalkMap (analyticToZariski X) (analytificationRingMap X).hom p

/-- The actual adjunction unit induces the semilinear analytification map on module stalks. -/
def analytificationModuleStalkMap (M : X.left.Modules) (p : AlgebraicGeometry.ComplexPoint X) :
    (sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).obj M →ₛₗ[
      analytificationScalarStalkMap X p]
    (sheafModuleStalkFunctor (analyticRing X) p).obj ((analytifyModules X).obj M) :=
  ringedModuleStalkMap (analyticToZariski X) (analytificationRingMap X).hom p
    ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app M).val

/-- The scalar analytification map retains the actual regular-to-holomorphic germ. -/
theorem analytificationScalarStalkMap_germ (p : AlgebraicGeometry.ComplexPoint X)
    (U : X.left.Opens) (hp : p.underlying ∈ U) (s : Γ(X.left, U)) :
    analytificationScalarStalkMap X p
      (TopCat.Presheaf.germ X.left.ringCatSheaf.obj U p.underlying hp s) =
      TopCat.Presheaf.germ (analyticRing X).obj ((Opens.map (analyticToZariski X)).obj U)
        p hp (regularToHolomorphic X U s) :=
  ringedScalarStalkMap_germ (analyticToZariski X) (analytificationRingMap X).hom p U hp s

/-- Naturality of the actual adjunction unit is retained by its semilinear stalk maps. -/
theorem analytificationModuleStalkMap_naturality {M N : X.left.Modules} (a : M ⟶ N)
    (p : AlgebraicGeometry.ComplexPoint X)
    (m : (sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).obj M) :
    moduleStalkMap ((analytifyModules X).map a).val p (analytificationModuleStalkMap X M p m) =
      analytificationModuleStalkMap X N p (moduleStalkMap a.val p.underlying m) := by
  apply ringedModuleStalkMap_naturality (analyticToZariski X)
    (analytificationRingMap X).hom p
    ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app M).val
    ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app N).val
    a.val ((analytifyModules X).map a).val _ m
  exact congrArg SheafOfModules.Hom.val
    ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.naturality a)

/-- The actual module analytification map uses the adjunction unit on section germs. -/
theorem analytificationModuleStalkMap_germ (M : X.left.Modules)
    (p : AlgebraicGeometry.ComplexPoint X) (U : X.left.Opens) (hp : p.underlying ∈ U)
    (m : M.val.obj (Opposite.op U)) :
    analytificationModuleStalkMap X M p
      (TopCat.Presheaf.germ M.val.presheaf U p.underlying hp m) =
    TopCat.Presheaf.germ ((analytifyModules X).obj M).val.presheaf
      ((Opens.map (analyticToZariski X)).obj U) p hp
      (((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app M).val.app
        (Opposite.op U) m) :=
  ringedModuleStalkAddMap_germ (analyticToZariski X) (analytificationRingMap X).hom p
    ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app M).val U hp m

#print axioms analytificationModuleStalkMap_germ
#print axioms analytificationModuleStalkMap_naturality
#print axioms analytificationScalarStalkMap_germ
#print axioms analytificationScalarStalkMap
#print axioms analytificationModuleStalkMap
end HodgeLean.Foundations.LefschetzOneOne
