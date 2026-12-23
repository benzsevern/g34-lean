module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedUnitSourceRestriction
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingSheaf

/-! Evaluated algebraic transition units on arbitrary subordinate analytic opens. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate the actual algebraic transition on the chart intersection and restrict to the given analytic open.
Source: Serre, GAGA, §2; Hartshorne, Algebraic Geometry, II.6, local trivializations. -/
def analytifiedTransition (c : Curves.Picard.LineBundles.Cocycle X.left) (i j : c.I)
    (V : Open X)
    (hi : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens i))
    (hj : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj (c.opens j)) :
    (Section X V)ˣ :=
  analytifyUnitHom X (c.opens i ⊓ c.opens j) V (le_inf hi hj)
    (c.value i j (c.opens i ⊓ c.opens j) inf_le_left inf_le_right)

/-- Any algebraic common subordinate open gives the same evaluated transition unit.
Source: Serre, GAGA, §2, naturality of evaluation of regular functions. -/
theorem analytifiedTransition_of_source (c : Curves.Picard.LineBundles.Cocycle X.left)
    (i j : c.I) (U : X.left.Opens) (hi : U ≤ c.opens i) (hj : U ≤ c.opens j)
    (V : Open X) (hV : V ≤ (TopologicalSpace.Opens.map (analyticToZariski X)).obj U) :
    analytifiedTransition X c i j V
        (hV.trans ((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE hi)).le)
        (hV.trans ((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE hj)).le) =
      analytifyUnitHom X U V hV (c.value i j U hi hj) := by
  let T := c.opens i ⊓ c.opens j
  have hUT : U ≤ T := le_inf hi hj
  have h := analytifyUnitHom_source_restrict X hUT
    (c.value i j T inf_le_left inf_le_right) V hV
  exact h.symm.trans (congrArg (analytifyUnitHom X U V hV)
    (c.restrict i j T U hi hj inf_le_left inf_le_right hUT))

/-- On an inverse-image algebraic common open, the transition coefficient is its literal structure-sheaf evaluation.
Source: Serre, GAGA, §2, analytification of regular transition functions. -/
theorem analytifiedTransition_source_value (c : Curves.Picard.LineBundles.Cocycle X.left)
    (i j : c.I) (U : X.left.Opens) (hi : U ≤ c.opens i) (hj : U ≤ c.opens j) :
    (analytifiedTransition X c i j
        ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U)
        (((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE hi)).le)
        (((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE hj)).le) :
      Section X ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U)) =
      (analytificationRingMap X).hom.app (Opposite.op U) (c.value i j U hi hj : Γ(X.left, U)) := by
  have h := congrArg Units.val (analytifiedTransition_of_source X c i j U hi hj
    ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U) le_rfl)
  refine h.trans ?_
  change (analyticRing X).obj.map
      (𝟙 (Opposite.op ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U)))
        ((analytificationRingMap X).hom.app (Opposite.op U) (c.value i j U hi hj : Γ(X.left, U))) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

#print axioms analytifiedTransition_source_value
#print axioms analytifiedTransition_of_source
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
