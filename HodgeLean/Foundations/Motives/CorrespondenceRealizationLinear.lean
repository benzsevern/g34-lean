module

public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs
public import HodgeLean.Foundations.Motives.CorrespondenceMultiplicationEndpoints

@[expose] public section

/-! # Linear realization and scalar Chow factors
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Quotient realization preserves addition in every degree. -/
theorem realize_add (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (a b : a3i_ChowTotal X.left) :
    realize X p (a + b) = realize X p a + realize X p b := by
  refine QuotientAddGroup.induction_on a ?_
  intro c
  refine QuotientAddGroup.induction_on b ?_
  intro d
  change realize X p (cycleQuotient X.left c + cycleQuotient X.left d) =
    realize X p (cycleQuotient X.left c) + realize X p (cycleQuotient X.left d)
  rw [← map_add, realize_representative_aux, realize_representative_aux,
    realize_representative_aux]
  exact (ccm6_cycleClass_linear_aux X p 0 c d).1

/-- Quotient realization preserves the zero class in every degree. -/
theorem realize_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ) :
    realize X p 0 = 0 := by
  have h := realize_add X p 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Rational scaling on cycle representatives passes through realization. -/
theorem realize_cycle_smul (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (r : ℚ) (c : AlgebraicCycle X.left ℚ) :
    realize X p (cycleQuotient X.left (a3m_smul r c)) =
      r • realize X p (cycleQuotient X.left c) := by
  rw [realize_representative_aux, realize_representative_aux]
  exact (ccm6_cycleClass_linear_aux X p r c 0).2

/-- A scalar fundamental Chow factor realizes multiplicatively in every degree. -/
theorem chowMul_realize_zero_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (0 : ℤ)) :
    realize X p (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (Nat.zero_add (2 * p)) (realize X 0 a) (realize X p b) := by
  classical
  simp only [chowPiece, le_refl, ↓reduceIte, Int.toNat_zero] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  refine QuotientAddGroup.induction_on b ?_
  intro d
  change realize X p (a3i_chowMul X.left (cycleQuotient X.left c)
    (cycleQuotient X.left d)) =
      (cupProductOf X).cup (Nat.zero_add (2 * p))
        (realize X 0 (cycleQuotient X.left c)) (realize X p (cycleQuotient X.left d))
  let r := c (genericPoint X.left)
  have heq : c = a3m_smul r (a3i_fundamental X.left) := by
    change c = a3m_smul r (Function.locallyFinsuppWithin.single (genericPoint X.left) 1)
    exact (codim_zero_cycle_eq_single X.left c hc).trans (a3i_single_eq_smul _ r)
  rw [heq, chowMul_fundamental_smul_cycle, realize_cycle_smul,
    realize_representative_degree_zero X (dim X.left) rfl]
  have hclass : ccm3_cycleClass X 0 (a3m_smul r (a3i_fundamental X.left)) =
      r • cupUnit X := cycleClass_generic_smul X r
  rw [hclass, cup_smul_unit_left]

/-- The scalar left-factor formula transports its output index explicitly. -/
theorem chowMul_realize_zero_left_indexed (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p k : ℕ) (hpk : p = k) (hcup : 0 + 2 * p = 2 * k)
    (a b : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (0 : ℤ)) :
    realize X k (a3i_chowMul X.left a b) =
      (cupProductOf X).cup hcup (realize X 0 a) (realize X p b) := by
  subst k
  exact chowMul_realize_zero_left X p a b ha

/-- A scalar right Chow factor realizes multiplicatively in every degree. -/
theorem chowMul_realize_zero_right (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (a b : a3i_ChowTotal X.left)
    (hb : b ∈ chowPiece X.left (0 : ℤ)) :
    realize X p (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (Nat.add_zero (2 * p)) (realize X p a) (realize X 0 b) := by
  rw [a3i_chowMul_comm X a b, chowMul_realize_zero_left X p b a hb]
  have h := (cupProductOf X).graded_comm (i := 2 * p) (j := 0) (k := 2 * p)
    (Nat.add_zero (2 * p)) (Nat.zero_add (2 * p)) (realize X p a) (realize X 0 b)
  simpa only [Nat.mul_zero, pow_zero, one_smul] using h

end HodgeLean.Foundations.Motives
