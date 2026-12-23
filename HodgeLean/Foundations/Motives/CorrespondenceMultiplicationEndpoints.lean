module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles

@[expose] public section

/-! # Multiplication realization at the endpoints
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Every scalar multiple of the fundamental cycle meets every cycle properly.
Source: Fulton, Intersection Theory, second edition, §8.3. -/
theorem fundamental_smul_meets (X : Scheme) [IsIntegral X] [IsNoetherian X]
    (r : ℚ) (c : AlgebraicCycle X ℚ) :
    a3i_CyclesMeetProperly X (a3m_smul r (a3i_fundamental X)) c := by
  classical
  intro u v hu hv
  have huη : u = genericPoint X := by
    by_contra hn
    apply hu
    simp only [a3m_smul_apply, a3i_fundamental,
      Function.locallyFinsuppWithin.single_apply, hn, ite_false, mul_zero]
  subst u
  exact a3sv_generic_meetProperly X v

/-- Multiplication by a scalar fundamental cycle scales a cycle representative.
Source: Fulton, Intersection Theory, second edition, §8.3. -/
theorem chowMul_fundamental_smul_cycle (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r : ℚ) (c : AlgebraicCycle X.left ℚ) :
    a3i_chowMul X.left
        (cycleQuotient X.left (a3m_smul r (a3i_fundamental X.left)))
        (cycleQuotient X.left c) = cycleQuotient X.left (a3m_smul r c) := by
  change a3i_chowMul X.left (QuotientAddGroup.mk _) (QuotientAddGroup.mk _) = _
  rw [a3i_chowMul_mk X _ _ (fundamental_smul_meets X.left r c),
    a3o_intersect_smul_left, a3i_intersect_fundamental_left]
  rfl

/-- Endpoint realization preserves rational scaling of cycle representatives.
Source: Fulton, Intersection Theory, second edition, §19.1. -/
theorem realize_endpoint_smul (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (hp : p = 0 ∨ p = dim X.left) (r : ℚ) (c : AlgebraicCycle X.left ℚ) :
    realize X p (cycleQuotient X.left (a3m_smul r c)) =
      r • realize X p (cycleQuotient X.left c) := by
  rcases hp with rfl | rfl
  · rw [realize_representative_degree_zero X (dim X.left) rfl,
      realize_representative_degree_zero X (dim X.left) rfl]
    exact (ccm6_cycleClass_linear_aux X 0 r c 0).2
  · rw [realize_representative_top X (dim X.left) rfl,
      realize_representative_top X (dim X.left) rfl]
    exact (ccm6_cycleClass_linear_aux X (dim X.left) r c 0).2

/-- Cup product by a scalar unit is scalar multiplication in every degree.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem cup_smul_unit_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (k : ℕ) (r : ℚ) (a : HQ X k) :
    (cupProductOf X).cup (Nat.zero_add k) (r • cupUnit X) a = r • a := by
  have hu : (cupProductOf X).cup (Nat.zero_add k) (cupUnit X) a = a :=
    (cupProductOf X).one_cup a
  rw [map_smul]
  change r • ((cupProductOf X).cup (Nat.zero_add k) (cupUnit X) a) = r • a
  exact congrArg (fun v : HQ X k => r • v) hu

/-- A codimension-zero left factor realizes multiplicatively in the endpoint degrees.
Source: Fulton, Intersection Theory, second edition, §§8.3, 19.1. -/
theorem chowMul_realize_zero_left_endpoint (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (hp : p = 0 ∨ p = dim X.left) (a b : a3i_ChowTotal X.left)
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
  rw [heq, chowMul_fundamental_smul_cycle, realize_endpoint_smul X p hp r d,
    realize_representative_degree_zero X (dim X.left) rfl]
  have hclass : ccm3_cycleClass X 0 (a3m_smul r (a3i_fundamental X.left)) =
      r • cupUnit X := cycleClass_generic_smul X r
  rw [hclass, cup_smul_unit_left]

/-- A codimension-zero right factor realizes multiplicatively in the endpoint degrees.
Source: Fulton, Intersection Theory, second edition, §§8.3, 19.1. -/
theorem chowMul_realize_zero_right_endpoint (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (hp : p = 0 ∨ p = dim X.left) (a b : a3i_ChowTotal X.left)
    (hb : b ∈ chowPiece X.left (0 : ℤ)) :
    realize X p (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (Nat.add_zero (2 * p)) (realize X p a) (realize X 0 b) := by
  rw [a3i_chowMul_comm X a b, chowMul_realize_zero_left_endpoint X p hp b a hb]
  have h := (cupProductOf X).graded_comm (i := 2 * p) (j := 0) (k := 2 * p)
    (Nat.add_zero (2 * p)) (Nat.zero_add (2 * p)) (realize X p a) (realize X 0 b)
  simpa only [Nat.mul_zero, pow_zero, one_smul] using h

/-- The left endpoint comparison transports to an explicitly equal output index.
Source: Fulton, Intersection Theory, second edition, §§8.3, 19.1. -/
theorem chowMul_realize_zero_left_endpoint_indexed (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p k : ℕ) (hpk : p = k) (hp : p = 0 ∨ p = dim X.left)
    (hcup : 0 + 2 * p = 2 * k) (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (0 : ℤ)) :
    realize X k (a3i_chowMul X.left a b) =
      (cupProductOf X).cup hcup (realize X 0 a) (realize X p b) := by
  subst k
  exact chowMul_realize_zero_left_endpoint X p hp a b ha

end HodgeLean.Foundations.Motives
