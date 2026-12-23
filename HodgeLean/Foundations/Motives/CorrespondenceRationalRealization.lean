module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear

@[expose] public section

/-! # Generator criterion for descent of cycle realization
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Vanishing on total rational equivalence is equivalent to vanishing on its principal generators. -/
theorem cycleClass_ratAll_zero_iff_generators (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ) :
    (∀ c : AlgebraicCycle X.left ℚ, c ∈ a3i_ratAll X.left → ccm3_cycleClass X p c = 0) ↔
    ∀ (k : ℕ) (w : X.left) (φ : (cycleComponent X.left w).functionField),
      Order.height w = (k + 1 : ℕ) → φ ≠ 0 →
        ccm3_cycleClass X p (a2_principalCycle X.left ℚ w φ) = 0 := by
  constructor
  · intro h k w φ hw hφ
    apply h
    apply (le_iSup (fun j => a2_ratEquivDim X.left ℚ j) k)
    apply AddSubgroup.subset_closure
    refine ⟨w, φ, 1, hw, hφ, ?_⟩
    ext x
    simp only [Function.locallyFinsuppWithin.mapRange_apply, one_mul]
  · intro h c hc
    have hle : a3i_ratAll X.left ≤ (cycleClassAddHom X p).ker := by
      change (⨆ k : ℕ, a2_ratEquivDim X.left ℚ k) ≤ _
      apply iSup_le
      intro k
      apply (AddSubgroup.closure_le _).mpr
      rintro d ⟨w, φ, r, hw, hφ, rfl⟩
      change ccm3_cycleClass X p ((a2_principalCycle X.left ℚ w φ).mapRange
        (r * ·) (mul_zero r)) = 0
      rw [(ccm6_cycleClass_linear_aux X p r (a2_principalCycle X.left ℚ w φ) 0).2,
        h k w φ hw hφ, smul_zero]
    exact hle hc

/-- Representative independence is equivalent to vanishing on total rational equivalence. -/
theorem realize_representative_iff_ratAll (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ) :
    (∀ a : AlgebraicCycle X.left ℚ,
      realize X p (cycleQuotient X.left a) = ccm3_cycleClass X p a) ↔
    (∀ c : AlgebraicCycle X.left ℚ, c ∈ a3i_ratAll X.left → ccm3_cycleClass X p c = 0) := by
  constructor
  · intro h c hc
    have hq : cycleQuotient X.left c = 0 := (QuotientAddGroup.eq_zero_iff c).mpr hc
    have hz := h 0
    rw [map_zero] at hz
    have hclass := h c
    rw [hq] at hclass
    exact hclass.symm.trans (hz.trans (cycleClassAddHom X p).map_zero)
  · intro h a
    let d := (cycleQuotient X.left a).out
    have hq : cycleQuotient X.left d = cycleQuotient X.left a := Quotient.out_eq _
    have hr := QuotientAddGroup.eq_iff_sub_mem.mp hq
    have hz := h (d - a) hr
    change cycleClassAddHom X p (d - a) = 0 at hz
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

/-- Rational cycles in a different dimension have zero realization in degree `2*p`. -/
theorem cycleClass_ratEquivDim_wrong_degree (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p k : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n)
    (hk : k ≠ n - p) (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a2_ratEquivDim X.left ℚ k) : ccm3_cycleClass X p c = 0 := by
  have hproj := cycleClass_dimensionProjection X n p hX hp c
  rw [dimensionProjection_of_dim X.left (n - p) k c
    (a2_ratEquivDim_le_dimCycles X ℚ k hc), if_neg hk] at hproj
  exact hproj.symm.trans (cycleClassAddHom X p).map_zero

end HodgeLean.Foundations.Motives
