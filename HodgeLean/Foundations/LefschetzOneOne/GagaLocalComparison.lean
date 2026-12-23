module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackFaithfulness
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestrictionMaps
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleMorphisms

@[expose] public section

/-! # Injective comparison on actual algebraic frame opens -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
open StageTwo.AnalyticPullback
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

local instance (U : X.left.Opens) :
    (Over.post (X := U) (TopologicalSpace.Opens.map (analyticToZariski X))).IsContinuous
      ((Opens.grothendieckTopology X.left).over U)
      ((Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint X))).over
        ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U)) :=
  opensOverPostSiteContinuous (analyticToZariski X) U

/-- Analytic pullback on a frame open detects its actual framed module morphisms. -/
theorem analytic_over_map_injective_of_frames (U : X.left.Opens)
    {M N : SheafOfModules.{0} (X.left.ringCatSheaf.over U)}
    (eM : M ≅ SheafOfModules.unit (X.left.ringCatSheaf.over U))
    (eN : N ≅ SheafOfModules.unit (X.left.ringCatSheaf.over U)) :
    Function.Injective (fun f : M ⟶ N ↦
      (SheafOfModules.pullback
        (overRingMap (analyticToZariski X) (analytificationRingMap X) U)).map f) := by
  letI : (Over.post (X := U) (TopologicalSpace.Opens.map (analyticToZariski X))).Final :=
    opensOverPostFinal (analyticToZariski X) U
  exact pullback_map_injective_of_frames
    (overRingMap (analyticToZariski X) (analytificationRingMap X) U)
    (fun V ↦ regularToHolomorphic_injective X V.left) eM eN

/-- Equality after analytification gives equality on any simultaneous frame open. -/
theorem analytify_map_eq_on_frame_open {M N : X.left.Modules} (f g : M ⟶ N)
    (hfg : (analytifyModules X).map f = (analytifyModules X).map g)
    (U : X.left.Opens) (eM : M.restrict U.ι ≅ unit U.toScheme)
    (eN : N.restrict U.ι ≅ unit U.toScheme) :
    (Scheme.Modules.restrictFunctor U.ι).map f =
      (Scheme.Modules.restrictFunctor U.ι).map g := by
  have hlocal := eq_map_natIso
    (pullbackOverIso (analyticToZariski X) (analytificationRingMap X) U) f g
    ((SheafOfModules.overFunctor (analyticRing X)
      ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U)).congr_map hfg)
  have he : f.over U = g.over U :=
    analytic_over_map_injective_of_frames X U (frameOver eM) (frameOver eN) hlocal
  exact eq_map_natIso (Scheme.Modules.overFunctorEquiv U) f g
    ((Scheme.Modules.overEquiv U).functor.congr_map he)

#print axioms analytic_over_map_injective_of_frames
#print axioms analytify_map_eq_on_frame_open
end HodgeLean.Foundations.LefschetzOneOne
