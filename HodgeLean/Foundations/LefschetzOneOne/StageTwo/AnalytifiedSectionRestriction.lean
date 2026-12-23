module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedUnitRestriction

/-! Naturality of regular-section evaluation in explicit section coordinates. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The fixed structure-sheaf map as a ring homomorphism with explicit analytic section codomain.
Source: Serre, GAGA, §2, the morphism of structure sheaves. -/
def analytifySectionHom (U : X.left.Opens) :
    Γ(X.left, U) →+* Section X ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U) :=
  ((analytificationRingMap X).hom.app (Opposite.op U)).hom

/-- The fixed ringed-space map evaluates a restricted regular section by restricting its evaluation.
Source: Serre, GAGA, §2, the morphism of structure sheaves. -/
theorem analytifySection_restrict {U W : X.left.Opens} (h : U ≤ W) (s : Γ(X.left, W)) :
    (analytificationRingMap X).hom.app (Opposite.op U) (X.left.presheaf.map (homOfLE h).op s) =
      (analyticRing X).obj.map
        ((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE h)).op
        ((analytificationRingMap X).hom.app (Opposite.op W) s) := by
  exact NatTrans.naturality_apply (analytificationRingMap X).hom (homOfLE h).op _

#print axioms analytifySectionHom
#print axioms analytifySection_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
