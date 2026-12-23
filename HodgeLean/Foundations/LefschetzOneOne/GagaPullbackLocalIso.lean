module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalIsoStalk
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestrictionMaps
public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport

@[expose] public section

/-! # Analytification retains neighbourhood isomorphisms on actual stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
open StageTwo.AnalyticPullback
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

local instance pullbackLocalIsoOverSiteContinuous (U : X.left.Opens) :
    (Over.post (X := U) (Opens.map (analyticToZariski X))).IsContinuous
      ((Opens.grothendieckTopology X.left).over U)
      ((Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint X))).over
        ((Opens.map (analyticToZariski X)).obj U)) :=
  opensOverPostSiteContinuous (analyticToZariski X) U

/-- An algebraic map invertible on an open pulls back to an invertible map on its inverse image. -/
theorem analytification_over_isIso {M N : X.left.Modules} (f : M ⟶ N) (U : X.left.Opens)
    [IsIso (f.over U)] :
    IsIso (((analytifyModules X).map f).over ((Opens.map (analyticToZariski X)).obj U)) := by
  exact (NatIso.isIso_map_iff
    (pullbackOverIso (analyticToZariski X) (analytificationRingMap X) U) f).mpr
      (inferInstanceAs (IsIso ((SheafOfModules.pullback
        (overRingMap (analyticToZariski X) (analytificationRingMap X) U)).map (f.over U))))

/-- A map invertible near the algebraic point gives an invertible actual analytic stalk map. -/
theorem analytification_stalkMap_isIso_of_over {M N : X.left.Modules} (f : M ⟶ N)
    (U : X.left.Opens) (p : AlgebraicGeometry.ComplexPoint X) (hp : p.underlying ∈ U)
    [IsIso (f.over U)] :
    IsIso ((sheafModuleStalkFunctor (analyticRing X) p).map ((analytifyModules X).map f)) := by
  letI := analytification_over_isIso X f U
  exact sheafModuleStalkMap_isIso_of_over
    (U := (Opens.map (analyticToZariski X)).obj U) hp ((analytifyModules X).map f)

#print axioms analytification_stalkMap_isIso_of_over
#print axioms analytification_over_isIso
end HodgeLean.Foundations.LefschetzOneOne
