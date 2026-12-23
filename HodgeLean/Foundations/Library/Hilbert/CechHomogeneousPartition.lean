module

public import HodgeLean.Foundations.Library.Hilbert.CechPowerPartition
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

/-! # Homogeneous coefficients for coordinate-power partitions -/
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace HodgeLean.Foundations.Library.Hilbert
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projection of a product by a homogeneous factor retains the complementary
degree of the other factor. -/
theorem homogeneousComponent_mul_of_right_homogeneous {ι R : Type*} [CommRing R]
    (p q : MvPolynomial ι R) {r N : ℕ} (hq : q.IsHomogeneous r) (h : r ≤ N) :
    homogeneousComponent N (p * q) = homogeneousComponent (N - r) p * q := by
  have ht := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (𝒜 := homogeneousSubmodule ι R) (a := p) hq h
  change (MvPolynomial.decomposition.decompose' (p * q) N : MvPolynomial ι R) =
    (MvPolynomial.decomposition.decompose' p (N - r) : MvPolynomial ι R) * q at ht
  simpa only [MvPolynomial.decomposition.decompose'_apply] using ht

/-- Checked: a power of a linear form is a sum of prescribed equal coordinate
powers with coefficients of exactly the complementary homogeneous degree.
Source: Hartshorne II.2, Proposition 2.2, with homogeneous denominator clearing
as in II.5 and III.4. -/
theorem homogeneous_coordinate_power_partition {ι R : Type*} [Fintype ι] [CommRing R]
    (w : ι → R) (r : ℕ) :
    ∃ N : ℕ, r ≤ N ∧ ∃ b : ι → MvPolynomial ι R,
      (∀ j, (b j).IsHomogeneous (N - r)) ∧
      ∑ j, b j * X j ^ r = (∑ j, w j • X j) ^ N := by
  classical
  obtain ⟨K, b, hb⟩ := linearCombination_power_partition
    (fun j : ι => (X j : MvPolynomial ι R)) (fun j => C (w j)) (fun _ => r)
  let L : MvPolynomial ι R := ∑ j, w j • X j
  have hL : L.IsHomogeneous 1 := by
    change (∑ j, w j • X j) ∈ homogeneousSubmodule ι R 1
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (isHomogeneous_X R j))
  have hb' : ∑ j, (L ^ r * b j) * X j ^ r = L ^ (r + K) := by
    rw [show (∑ j, (L ^ r * b j) * X j ^ r) = L ^ r * (∑ j, b j * X j ^ r) by
      simp only [mul_assoc, Finset.mul_sum]]
    have he : (∑ j, C (w j) * X j) = L := by simp only [L, smul_eq_C_mul]
    rw [hb, he, ← pow_add]
  refine ⟨r + K, Nat.le_add_right r K, fun j => homogeneousComponent K (L ^ r * b j), ?_, ?_⟩
  · intro j
    simpa only [Nat.add_sub_cancel_left] using homogeneousComponent_isHomogeneous K (L ^ r * b j)
  · have hp : (L ^ (r + K)).IsHomogeneous (r + K) := by
      simpa only [one_mul] using hL.pow (r + K)
    have hh := congrArg (homogeneousComponent (r + K)) hb'
    rw [map_sum, homogeneousComponent_eq_self hp] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [homogeneousComponent_mul_of_right_homogeneous _ _ (isHomogeneous_X_pow j r)
      (Nat.le_add_right r K), Nat.add_sub_cancel_left]

#print axioms homogeneousComponent_mul_of_right_homogeneous
#print axioms homogeneous_coordinate_power_partition
end HodgeLean.Foundations.Library.Hilbert
