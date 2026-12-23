module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Uniform approximation from summable truncation increments -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- An eventually constant sequence is uniformly approximated by any
truncation whose remaining increments have a summable upper bound.
Source: Bourbaki, General Topology, ch. IX, §1, polygon inequality;
Mathlib `dist_le_range_sum_of_dist_le` and `Summable.sum_le_tsum`. -/
theorem boundary_eventually_constant_tail_bound {E : Type*} [PseudoMetricSpace E]
    (u : ℕ → E) (x : E) (d : ℕ → ℝ) (hd : Summable d) (hpos : ∀ k, 0 ≤ d k)
    (hu : ∀ᶠ k in atTop, u k = x) (N m : ℕ) (hm : N ≤ m)
    (hstep : ∀ k, N ≤ k → dist (u k) (u (k + 1)) ≤ d k) :
    dist (u m) x ≤ ∑' k : ℕ, d (k + m) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp hu
  let l := L + m
  have heq : u (l + m) = x := hL (l + m) (by omega)
  rw [← heq]
  have hpoly := dist_le_range_sum_of_dist_le (f := fun k ↦ u (k + m))
    (d := fun k ↦ d (k + m)) l (fun {k} _ ↦ by
      simpa only [Nat.add_right_comm k 1 m] using
        hstep (k + m) (by omega))
  simpa only [Nat.zero_add] using hpoly.trans (((summable_nat_add_iff m).mpr hd).sum_le_tsum _
    (fun k _ ↦ hpos (k + m)))

#print axioms boundary_eventually_constant_tail_bound


/-- Polynomial envelopes multiplied by a strictly decaying exponential
are summable along the unit-height truncation blocks.
Source: Mathlib `Real.summable_pow_mul_exp_neg_nat_mul`; Schmid,
Invent. Math. 22 (1973), §8, summation of exponential strip estimates. -/
theorem boundary_polynomial_exponential_blocks_summable (D : ℕ) (K β : ℝ)
    (hβ : 0 < β) :
    Summable (fun k : ℕ ↦ K * ((k : ℝ) + 2) ^ D * Real.exp (-β * ((k : ℝ) + 1))) := by
  have hs := ((summable_nat_add_iff 2).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul D hβ)).mul_left (K * Real.exp β)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hs
  apply hs.congr
  intro k
  have he : Real.exp (-β * ((k : ℝ) + 1)) =
      Real.exp β * Real.exp (-β * ((k : ℝ) + 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

#print axioms boundary_polynomial_exponential_blocks_summable
end HodgeLean.Foundations.Program
