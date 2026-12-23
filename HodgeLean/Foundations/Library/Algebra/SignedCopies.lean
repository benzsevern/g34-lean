module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section

/-! # Finite repeated factors for signed integral coefficients -/
noncomputable section
namespace HodgeLean.Foundations

/-- Retain the original selected index and exactly its absolute coefficient many copies.
Source: G34 v1.5, Proposition 4.6, step 1. -/
abbrev SignedCopies {B : Type*} (t : Finset B) (n : B → ℤ) :=
  (b : t) × Fin (n b.val).natAbs

/-- Summing the signed copies recovers the original integral coefficients in any group.
Source: integer scalar multiplication; G34 v1.5, Proposition 4.6, step 1. -/
theorem signedCopies_sum {B A : Type*} [AddCommGroup A]
    (t : Finset B) (n : B → ℤ) (a : B → A) :
    (∑ c : SignedCopies t n, if 0 ≤ n c.1.val then a c.1.val else -a c.1.val) =
      ∑ b ∈ t, n b • a b := by
  classical
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have he (b : B) : (n b).natAbs • (if 0 ≤ n b then a b else -a b) = n b • a b := by
    cases hn : n b with
    | ofNat m => simp
    | negSucc m => simp
  simp_rw [he]
  exact Finset.sum_coe_sort t (fun b => n b • a b)

/-- The product of signed copies retains inverses exactly at negative coefficients.
Source: integer powers; G34 v1.5, Proposition 4.6, step 1. -/
theorem signedCopies_prod {B A : Type*} [CommGroup A]
    (t : Finset B) (n : B → ℤ) (a : B → A) :
    (∏ c : SignedCopies t n, if 0 ≤ n c.1.val then a c.1.val else (a c.1.val)⁻¹) =
      ∏ b ∈ t, a b ^ n b := by
  classical
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he (b : B) : (if 0 ≤ n b then a b else (a b)⁻¹) ^ (n b).natAbs = a b ^ n b := by
    cases hn : n b with
    | ofNat m => simp
    | negSucc m => simp [zpow_negSucc]
  simp_rw [he]
  exact Finset.prod_coe_sort t (fun b => a b ^ n b)

#print axioms signedCopies_sum
#print axioms signedCopies_prod
end HodgeLean.Foundations
