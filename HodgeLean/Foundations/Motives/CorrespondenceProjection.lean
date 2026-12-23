module

public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Proper flat projection on the total Chow quotient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Proper meeting with a flat inverse image descends to the pushed cycle. -/
theorem pushforward_meets_of_flat_pullback_meets {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (a : AlgebraicCycle X.left ℚ) (b : AlgebraicCycle Y.left ℚ)
    (hp : a3i_CyclesMeetProperly X.left a (ccm3_flatPullback f.left b)) :
    a3i_CyclesMeetProperly Y.left (a1p_pushforward f.left a) b := by
  classical
  intro y v hy hv
  have hex : ∃ t : f.left ⁻¹' {y},
      a t.val * (a1p_degree f.left t.val : ℚ) ≠ 0 := by
    by_contra h
    apply hy
    rw [a1p_pushforward_apply, ← finsum_set_coe_eq_finsum_mem]
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    by_contra ht
    exact h ⟨t, ht⟩
  obtain ⟨u, hu⟩ := hex
  have ha : a u.val ≠ 0 := left_ne_zero_of_mul hu
  have hdQ : (a1p_degree f.left u.val : ℚ) ≠ 0 := right_ne_zero_of_mul hu
  have hd : 0 < a1p_degree f.left u.val :=
    Nat.pos_of_ne_zero (by exact_mod_cast hdQ)
  have hfu : f.left u.val = y := u.property
  rw [← hfu]
  apply a3sv_image_meetProperly f u.val v ?_ hd
  intro w hw
  have hfw : f.left w = v := a3i_flatPullbackPrime_image f v w hw
  have hpb : ccm3_flatPullback f.left b w ≠ 0 := by
    rw [a3i_flatPullback_apply, hfw]
    exact mul_ne_zero hv hw
  exact hp u.val w ha hpb

/-- The total Chow projection formula follows by moving only the source representative. -/
theorem chow_projection_formula_total {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (a : a3i_ChowTotal X.left) (b : a3i_ChowTotal Y.left) :
    push X Y f (a3i_chowMul X.left a (flat X Y f b)) =
      a3i_chowMul Y.left (push X Y f a) b := by
  let β := b.out
  obtain ⟨α, hr, hp⟩ := IntersectionProductRing.moving_total X a.out
    (ccm3_flatPullback f.left β)
  have hq : cycleQuotient X.left α = cycleQuotient X.left a.out :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hr
  have eα : cycleQuotient X.left α = a := hq.trans (Quotient.out_eq a)
  have eβ : cycleQuotient Y.left β = b := Quotient.out_eq b
  have eflat : cycleQuotient X.left (ccm3_flatPullback f.left β) = flat X Y f b := rfl
  have epush : cycleQuotient Y.left (a1p_pushforward f.left α) = push X Y f a := by
    rw [← eα, push_cycleQuotient f α]
  have hleft : a3i_chowMul X.left a (flat X Y f b) =
      cycleQuotient X.left (a3i_intersect X.left α (ccm3_flatPullback f.left β)) := by
    rw [← eα, ← eflat]
    exact a3i_chowMul_mk X α _ hp
  have hpY := pushforward_meets_of_flat_pullback_meets f α β hp
  have hright : a3i_chowMul Y.left (push X Y f a) b =
      cycleQuotient Y.left (a3i_intersect Y.left (a1p_pushforward f.left α) β) := by
    rw [← epush, ← eβ]
    exact a3i_chowMul_mk Y _ β hpY
  rw [hleft, push_cycleQuotient f]
  exact (congrArg (cycleQuotient Y.left)
    (a3i_projection_global_assembly f α β hp hpY)).trans hright.symm

end HodgeLean.Foundations.Motives
