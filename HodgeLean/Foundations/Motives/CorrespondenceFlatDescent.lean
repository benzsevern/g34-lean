module

public import HodgeLean.Foundations.Motives.CorrespondenceDescent
public import HodgeLean.Foundations.Motives.CorrespondenceFlatGrading
public import HodgeLean.Adapters.IntersectionProductTransPullback

@[expose] public section

/-! # Principal-generator criterion for flat Chow descent
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Preservation of total rational equivalence by inverse image is detected on principal generators. -/
theorem flatPullback_ratAll_iff_principal {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) :
    (∀ a : AlgebraicCycle Y.left ℚ, a ∈ a3i_ratAll Y.left →
      ccm3_flatPullback f.left a ∈ a3i_ratAll X.left) ↔
    (∀ (k : ℕ) (w : Y.left) (φ : (cycleComponent Y.left w).functionField),
      Order.height w = (k + 1 : ℕ) → φ ≠ 0 →
      ccm3_flatPullback f.left (a2_principalCycle Y.left ℚ w φ) ∈ a3i_ratAll X.left) := by
  constructor
  · intro h k w φ hw hφ
    apply h
    apply (le_iSup (fun j => a2_ratEquivDim Y.left ℚ j) k)
    apply AddSubgroup.subset_closure
    refine ⟨w, φ, 1, hw, hφ, ?_⟩
    ext x
    simp only [Function.locallyFinsuppWithin.mapRange_apply, one_mul]
  · intro h a ha
    let F := IntersectionProductTrans_flatPullbackHom f
    have hle : a3i_ratAll Y.left ≤ (a3i_ratAll X.left).comap F := by
      apply iSup_le
      intro k
      apply (AddSubgroup.closure_le _).mpr
      rintro c ⟨w, φ, r, hw, hφ, rfl⟩
      change ccm3_flatPullback f.left
        ((a2_principalCycle Y.left ℚ w φ).mapRange (r * ·) (mul_zero r)) ∈ a3i_ratAll X.left
      rw [ccm6_flatPullback_smul f r]
      exact a3m_smul_mem_ratAll X.left r (h k w φ hw hφ)
    exact hle ha

/-- The representative formula for inverse image is equivalent to preservation of rational equivalence. -/
theorem flat_cycleQuotient_iff_ratAll {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) :
    (∀ a : AlgebraicCycle Y.left ℚ,
      flat X Y f (cycleQuotient Y.left a) =
        cycleQuotient X.left (ccm3_flatPullback f.left a)) ↔
    (∀ a : AlgebraicCycle Y.left ℚ, a ∈ a3i_ratAll Y.left →
      ccm3_flatPullback f.left a ∈ a3i_ratAll X.left) := by
  constructor
  · intro h a ha
    have hq : cycleQuotient Y.left a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
    have hzero := h 0
    rw [map_zero, IntersectionProductTrans_flatPullback_zero f, map_zero] at hzero
    have he := h a
    rw [hq, hzero] at he
    exact (QuotientAddGroup.eq_zero_iff _).mp he.symm
  · intro h a
    let F := IntersectionProductTrans_flatPullbackHom f
    change cycleQuotient X.left (F (cycleQuotient Y.left a).out) = cycleQuotient X.left (F a)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hout : (cycleQuotient Y.left a).out - a ∈ a3i_ratAll Y.left :=
      QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _)
    have hs := h _ hout
    change F ((cycleQuotient Y.left a).out - a) ∈ a3i_ratAll X.left at hs
    rw [map_sub] at hs
    exact hs

end HodgeLean.Foundations.Motives
