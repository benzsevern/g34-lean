module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingMap

/-! The actual map from the prescribed algebraic-module pullback to holomorphic matching coordinates. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

namespace AnalytifiedMatchingPullback

/-- The opens pushforward for the fixed analytification has its module left adjoint. -/
theorem matchingPushforwardIsRightAdjoint :
    (SheafOfModules.pushforward.{0} (F := TopologicalSpace.Opens.map (analyticToZariski X))
      (analytificationRingMap X)).IsRightAdjoint := by
  let φ := analytificationRingMap X
  letI : (PresheafOfModules.pushforward.{0}
      (F := TopologicalSpace.Opens.map (analyticToZariski X)) φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top
        (F := TopologicalSpace.Opens.map (analyticToZariski X)) φ.hom)
  exact (SheafOfModules.PullbackConstruction.adjunction.{0}
    (F := TopologicalSpace.Opens.map (analyticToZariski X)) φ).isRightAdjoint

end AnalytifiedMatchingPullback

attribute [local instance] AnalytifiedMatchingPullback.matchingPushforwardIsRightAdjoint

/-- The module-pullback adjoint of literal coefficient evaluation on matching sections.
Source: Serre, GAGA, §2, pullback of locally free sheaves. -/
def analytifiedMatchingHom (c : Curves.Picard.LineBundles.Cocycle X.left) :
    (analytifyModules X).obj (Curves.Picard.LineBundles.Matching.sheaf c) ⟶
      Matching.sheaf (analytifiedCocycle X c) :=
  ((SheafOfModules.pullbackPushforwardAdjunction.{0} (analytificationRingMap X)).homEquiv _ _).symm
    (evaluatedMatchingHom X c)

/-- The prescribed pullback map has exactly the original evaluated matching morphism as adjunct.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.pullbackPushforwardAdjunction. -/
theorem analytifiedMatchingHom_adjunct (c : Curves.Picard.LineBundles.Cocycle X.left) :
    (SheafOfModules.pullbackPushforwardAdjunction.{0} (analytificationRingMap X)).homEquiv
        (Curves.Picard.LineBundles.Matching.sheaf c) (Matching.sheaf (analytifiedCocycle X c))
        (analytifiedMatchingHom X c) = evaluatedMatchingHom X c :=
  Equiv.apply_symm_apply _ _

#print axioms analytifiedMatchingHom_adjunct
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
