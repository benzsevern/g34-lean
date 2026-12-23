module

public import HodgeLean.RealDefs.Port.AlgebraicGeometry.ComplexPoint.CoclassOrientation

@[expose] public section

/-! # Exact detection of the original complex local orientation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Evaluation one against the original point coclass characterizes the
original complex local orientation, with its scalar fixed exactly.
Source: Hatcher, Algebraic Topology, §3.3, local orientations. -/
theorem point_orientation_eq_of_coclass_evaluation (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom]
    (y : ComplexPoint X) (c : RelativeHomology ℚ (pointComplementPair y) (2 * d))
    (hc : analyticPointLocalCoclassDual X d y c = 1) :
    c = complexLocalOrientation X d y := by
  have hmem : c ∈ Submodule.span ℚ {complexLocalOrientation X d y} := by
    rw [span_complexLocalOrientation_eq_top]
    exact Submodule.mem_top
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
  have hq' : q = 1 := by
    rw [← hq, analyticPointLocalCoclass_apply_smul_complexLocalOrientation] at hc
    exact hc
  rw [← hq, hq', one_smul]

#print axioms point_orientation_eq_of_coclass_evaluation
end HodgeLean.Foundations.Motives
