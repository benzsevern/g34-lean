module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleSpanMembership
public import HodgeLean.Foundations.Motives.CorrespondenceCycleSingle

@[expose] public section

/-! # The range of cycle realization before passage to the quotient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every vector in the component span has a pure-codimension cycle representative. -/
theorem exists_codimCycle_of_mem_span (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (v : HQ X (2 * p)) (hv : v ∈ algebraicCycleClassSpan X p) :
    ∃ c : a3i_codimCycles X.left ℚ p, ccm3_cycleClass X p c.val = v := by
  classical
  let S : Submodule ℚ (HQ X (2 * p)) := {
    carrier := {v | ∃ c : a3i_codimCycles X.left ℚ p, ccm3_cycleClass X p c.val = v}
    zero_mem' := by
      refine ⟨0, ?_⟩
      have h := (ccm6_cycleClass_linear_aux X p 0 0 0).1
      rw [add_zero] at h
      exact left_eq_add.mp h
    add_mem' := by
      rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, (ccm6_cycleClass_linear_aux X p 0 c.val d.val).1⟩
    smul_mem' := by
      rintro r v ⟨c, rfl⟩
      refine ⟨⟨c.val.mapRange (r * ·) (mul_zero r), ?_⟩, ?_⟩
      · intro x hx
        apply c.property x
        intro hc
        exact hx (by simp only [Function.locallyFinsuppWithin.mapRange_apply, hc, mul_zero])
      · exact (ccm6_cycleClass_linear_aux X p r c.val 0).2 }
  have hle : algebraicCycleClassSpan X p ≤ S := by
    unfold algebraicCycleClassSpan
    refine sSup_le ?_
    rintro T ⟨x, hx, rfl⟩
    apply Submodule.span_le.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    refine ⟨⟨Function.locallyFinsuppWithin.single x 1, ?_⟩, ?_⟩
    · intro y hy
      by_cases h : y = x
      · simpa only [h] using hx
      · exact (hy (by simp only [Function.locallyFinsuppWithin.single_apply, h,
          Ne.symm h, ite_false])).elim
    · simpa only [one_smul] using cycleClass_single X p x hx 1
  exact hle hv

end HodgeLean.Foundations.Motives
