module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingFrameComparison
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ModuleIsoOnCover
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenCoverCoversTop

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluation identifies the prescribed module pullback with the holomorphic matching sheaf.
Source: Serre, GAGA, §2, analytification of locally free sheaves. -/
instance analytifiedMatchingHom_isIso (c : Curves.Picard.LineBundles.Cocycle X.left) :
    IsIso (analytifiedMatchingHom X c) := by
  apply module_isIso_of_coversTop (analyticRing X) (analytifiedCocycle X c).opens
    (opens_coversTop_of_pointwise _ (analytifiedCocycle X c).covers)
  intro i
  let e := AnalyticPullback.pullbackFrame (analyticToZariski X) (analytificationRingMap X)
    (c.opens i) (algebraicMatchingFrameOver c i)
  have he : IsIso e.hom := e.isIso_hom
  have hh := analytifiedMatchingHom_frame X c i
  haveI : IsIso ((SheafOfModules.overFunctor (analyticRing X)
      ((analytifiedCocycle X c).opens i)).map (analytifiedMatchingHom X c) ≫
        (Matching.frame (analytifiedCocycle X c) i).hom) := by
    exact hh.symm ▸ he
  exact IsIso.of_isIso_comp_right _ (Matching.frame (analytifiedCocycle X c) i).hom

#print axioms analytifiedMatchingHom_isIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
