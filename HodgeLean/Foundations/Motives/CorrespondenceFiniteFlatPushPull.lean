module

public import HodgeLean.Foundations.Motives.CorrespondenceProjection
public import HodgeLean.Foundations.Motives.CorrespondenceMultiplicationEndpoints
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteRank

@[expose] public section

/-! # Finite flat push-pull with the original generic residue degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite flat push-pull on the actual total Chow quotient scales every
cycle by the original generic residue-field degree.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.7, 8.1. -/
theorem finite_flat_push_pull_cycleQuotient
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] (c : AlgebraicCycle Y.left ℚ) :
    push X Y f (flat X Y f (cycleQuotient Y.left c)) =
      cycleQuotient Y.left (a3m_smul
        (a1p_degree f.left (genericPoint X.left) : ℚ) c) := by
  have hgen : f.left (genericPoint X.left) = genericPoint Y.left := by
    have h := flat_image_mem_genericPoints f.left (genericPoint X.left)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  have hfund : push X Y f (cycleQuotient X.left (a3i_fundamental X.left)) =
      cycleQuotient Y.left (a3m_smul
        (a1p_degree f.left (genericPoint X.left) : ℚ) (a3i_fundamental Y.left)) := by
    rw [push_cycleQuotient f]
    apply congrArg (cycleQuotient Y.left)
    unfold a3i_fundamental
    rw [a1p_pushforward_single, one_mul, hgen]
    exact a3i_single_eq_smul (genericPoint Y.left) _
  have hproj := chow_projection_formula_total f
    (cycleQuotient X.left (a3i_fundamental X.left)) (cycleQuotient Y.left c)
  have hu : a3i_chowMul X.left (cycleQuotient X.left (a3i_fundamental X.left))
      (flat X Y f (cycleQuotient Y.left c)) = flat X Y f (cycleQuotient Y.left c) :=
    a3i_chowMul_fundamental_left X _
  rw [hu, hfund] at hproj
  exact hproj.trans (chowMul_fundamental_smul_cycle Y _ c)

#print axioms finite_flat_push_pull_cycleQuotient
end HodgeLean.Foundations.Motives
