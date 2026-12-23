module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescentDefs
public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport

/-! Actual regular units evaluated and restricted on analytic opens. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate a regular unit by the fixed ringed-space map and restrict it to a subordinate analytic open.
Source: Serre, GAGA, §2, analytification of regular functions. -/
def analytifyUnitHom (U : X.left.Opens) (V : Open X)
    (h : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj U) :
    Γ(X.left, U)ˣ →* (Section X V)ˣ :=
  (Units.map ((analyticRing X).obj.map (homOfLE h).op).hom.toMonoidHom).comp
    (Units.map ((analytificationRingMap X).hom.app (Opposite.op U)).hom.toMonoidHom)

/-- Restriction of the evaluated unit is evaluation followed by restriction to the smaller open.
Source: Serre, GAGA, §2; functoriality of sheaf restriction. -/
theorem analytifyUnitHom_restrict (U : X.left.Opens) (u : Γ(X.left, U)ˣ)
    {V W : Open X} (h : W ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj U)
    (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom (analytifyUnitHom X U W h u) =
      analytifyUnitHom X U V (k.trans h) u := by
  apply Units.ext
  change (analyticRing X).obj.map (homOfLE k).op
      ((analyticRing X).obj.map (homOfLE h).op
        ((analytificationRingMap X).hom.app (Opposite.op U) (u : Γ(X.left, U)))) =
    (analyticRing X).obj.map (homOfLE (k.trans h)).op
      ((analytificationRingMap X).hom.app (Opposite.op U) (u : Γ(X.left, U)))
  have hm := (analyticRing X).obj.map_comp (homOfLE h).op (homOfLE k).op
  exact (congrArg (fun f => f ((analytificationRingMap X).hom.app (Opposite.op U)
    (u : Γ(X.left, U)))) hm).symm

#print axioms analytifyUnitHom_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
