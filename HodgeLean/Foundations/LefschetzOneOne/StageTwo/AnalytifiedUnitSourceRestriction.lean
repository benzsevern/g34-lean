module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedUnitRestriction

/-! Source-open restriction under the fixed analytification ring map. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Restricting a regular unit before analytification gives the same unit on every subordinate analytic open.
Source: Serre, GAGA, §2, naturality of evaluation of regular functions. -/
theorem analytifyUnitHom_source_restrict {U W : X.left.Opens} (h : U ≤ W)
    (u : Γ(X.left, W)ˣ) (V : Open X)
    (hV : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj U) :
    analytifyUnitHom X U V hV
        (Units.map (X.left.presheaf.map (homOfLE h).op).hom.toMonoidHom u) =
      analytifyUnitHom X W V
        (hV.trans ((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE h)).le) u := by
  apply Units.ext
  change (analyticRing X).obj.map (homOfLE hV).op
      ((analytificationRingMap X).hom.app (Opposite.op U)
        (X.left.presheaf.map (homOfLE h).op (u : Γ(X.left, W)))) =
    (analyticRing X).obj.map
      (homOfLE (hV.trans ((TopologicalSpace.Opens.map (analyticToZariski X)).map
        (homOfLE h)).le)).op
      ((analytificationRingMap X).hom.app (Opposite.op W) (u : Γ(X.left, W)))
  have hn : (analytificationRingMap X).hom.app (Opposite.op U)
        (X.left.presheaf.map (homOfLE h).op (u : Γ(X.left, W))) =
      (analyticRing X).obj.map
        ((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE h)).op
        ((analytificationRingMap X).hom.app (Opposite.op W) (u : Γ(X.left, W))) :=
    NatTrans.naturality_apply (analytificationRingMap X).hom (homOfLE h).op _
  rw [hn]
  have hm := (analyticRing X).obj.map_comp
    (((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE h)).op)
    (homOfLE hV).op
  exact (congrArg (fun f => f ((analytificationRingMap X).hom.app (Opposite.op W)
    (u : Γ(X.left, W)))) hm).symm

#print axioms analytifyUnitHom_source_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
