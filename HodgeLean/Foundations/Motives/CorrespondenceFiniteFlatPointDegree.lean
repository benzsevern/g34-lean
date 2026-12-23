module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatPushPull
public import HodgeLean.Foundations.Motives.CorrespondenceTopPushforward

@[expose] public section

/-! # Degree of the actual inverse image of a complex point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual inverse-image point cycle under a finite flat map has the
original generic residue-field degree. This uses algebraic push-pull and the
independent top-degree normalization only.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.7, 8.1. -/
theorem finite_flat_point_cycle_degree
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] (y : ComplexPoint Y) :
    AlgebraicCycle.degree X.hom (ccm3_flatPullbackPrime f.left y.underlying) =
      (a1p_degree f.left (genericPoint X.left) : ℚ) := by
  letI : SmoothOfRelativeDimension n Y.hom := by rw [← hY]; infer_instance
  have hyclosed : IsClosed ({y.underlying} : Set Y.left) :=
    ((pointEquivClosedPoint Y.hom) ⟨y.left, Over.w y⟩).2
  have hy : Order.coheight y.underlying = n :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed (f := Y.hom)
      y.underlying hyclosed
  let c : AlgebraicCycle Y.left ℚ := Function.locallyFinsuppWithin.single y.underlying 1
  have hc : c ∈ a3i_codimCycles Y.left ℚ n := a3m_single_mem_codimCycles Y.left n _ hy
  have hd := flatPullback_mem_codimCycles f n c hc
  have hp := proper_pushforward_mem_codimCycles n n n n hX hY le_rfl le_rfl
    (by omega) f _ hd
  have he := finite_flat_push_pull_cycleQuotient X Y f c
  have hs : a3m_smul (a1p_degree f.left (genericPoint X.left) : ℚ) c =
      Function.locallyFinsuppWithin.single y.underlying
        (a1p_degree f.left (genericPoint X.left) : ℚ) :=
    (a3i_single_eq_smul y.underlying _).symm
  rw [flat_cycleQuotient f c, push_cycleQuotient f, hs] at he
  have hleft : trace Y n (realize Y n (cycleQuotient Y.left
      (a1p_pushforward f.left (ccm3_flatPullback f.left c)))) =
      AlgebraicCycle.degree X.hom (ccm3_flatPullback f.left c) := by
    rw [realize_representative_top Y n hY, trace_cycleClass_eq_degree Y n hY _ hp,
      degree_pushforward f]
  have hright : trace Y n (realize Y n (cycleQuotient Y.left
      (Function.locallyFinsuppWithin.single y.underlying
        (a1p_degree f.left (genericPoint X.left) : ℚ)))) =
      (a1p_degree f.left (genericPoint X.left) : ℚ) := by
    rw [realize_representative_top Y n hY, cycleClass_single Y n y.underlying hy,
      map_smul, trace_point_normalization Y n hY y.underlying hy, smul_eq_mul, mul_one]
  have h := hleft.symm.trans ((congrArg (fun a => trace Y n (realize Y n a)) he).trans hright)
  simpa only [c, a3i_flatPullback_single] using h

#print axioms finite_flat_point_cycle_degree
end HodgeLean.Foundations.Motives
