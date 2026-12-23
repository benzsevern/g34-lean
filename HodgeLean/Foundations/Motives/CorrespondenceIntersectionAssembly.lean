module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeIntersection
public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs

@[expose] public section

/-! # Finite rational assembly of the prime intersection comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Cycle realization retains every coefficient in a finite expansion over a support set. -/
theorem cycleClass_finite_expansion (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [DecidableEq X.left]
    (p : ℕ) (c : AlgebraicCycle X.left ℚ) (s : Finset X.left)
    (hs : ∀ z ∉ s, c z = 0) :
    ccm3_cycleClass X p c = ∑ z ∈ s,
      c z • ccm3_cycleClass X p (Function.locallyFinsuppWithin.single z 1) := by
  have he := a3m_eq_sum_single c s hs
  conv_lhs => rw [he]
  change (cycleClassAddHom X p) (∑ z ∈ s,
    a3m_smul (c z) (Function.locallyFinsuppWithin.single z 1)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  exact (ccm6_cycleClass_linear_aux X p (c z) _ 0).2

/-- The prime intersection comparison extends bilinearly with the original rational coefficients. -/
theorem cycleClass_proper_intersection (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (c d : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_codimCycles X.left ℚ p) (hd : d ∈ a3i_codimCycles X.left ℚ q)
    (hcd : a3i_CyclesMeetProperly X.left c d) :
    ccm3_cycleClass X (p + q) (a3i_intersect X.left c d) =
      (cupProductOf X).cup (by omega) (ccm3_cycleClass X p c) (ccm3_cycleClass X q d) := by
  classical
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let s := c.finite_support.toFinset
  let t := d.finite_support.toFinset
  have hs : ∀ x ∉ s, c x = 0 := by
    intro x hx
    by_contra h
    exact hx (c.finite_support.mem_toFinset.mpr h)
  have ht : ∀ y ∉ t, d y = 0 := by
    intro y hy
    by_contra h
    exact hy (d.finite_support.mem_toFinset.mpr h)
  rw [cycleClass_finite_expansion X p c s hs, cycleClass_finite_expansion X q d t ht,
    a3c_intersect_eq_sum X.left c d s t hs ht]
  change (cycleClassAddHom X (p + q)) (∑ x ∈ s, ∑ y ∈ t,
    (a3i_intersectPrime X.left x y).mapRange (c x * d y * ·) (mul_zero _)) = _
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have hcx : c x ≠ 0 := c.finite_support.mem_toFinset.mp hx
  have hdy : d y ≠ 0 := d.finite_support.mem_toFinset.mp hy
  have hx' : Order.coheight x = p := hc x hcx
  have hy' : Order.coheight y = q := hd y hdy
  change ccm3_cycleClass X (p + q)
      ((a3i_intersectPrime X.left x y).mapRange (c x * d y * ·) (mul_zero _)) = _
  rw [(ccm6_cycleClass_linear_aux X (p + q) (c x * d y) _ 0).2,
    prime_intersection_cycleClass X p q x y hx' hy' (hcd x y hcx hdy),
    cycleClass_single X p x hx' 1, cycleClass_single X q y hy' 1,
    one_smul, one_smul, smul_smul, mul_comm (d y) (c x)]

/-- Moving a pure representative and descending its class yields the Chow product comparison. -/
theorem chowMul_realize_from_prime_intersection (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece X.left (q : ℤ)) :
    realize X (p + q) (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (by omega) (realize X p a) (realize X q b) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha hb
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  obtain ⟨d, hd, rfl⟩ := AddSubgroup.mem_map.mp hb
  obtain ⟨c', hc', hr, hmeet⟩ := a3i_moving X p c d hc
  have heq : cycleQuotient X.left c' = cycleQuotient X.left c :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hr
  rw [← heq]
  have hmul : a3i_chowMul X.left (cycleQuotient X.left c') (cycleQuotient X.left d) =
      cycleQuotient X.left (a3i_intersect X.left c' d) := a3i_chowMul_mk X c' d hmeet
  rw [hmul, realize_representative_aux, realize_representative_aux, realize_representative_aux]
  exact cycleClass_proper_intersection X p q c' d hc' hd hmeet

end HodgeLean.Foundations.Motives
