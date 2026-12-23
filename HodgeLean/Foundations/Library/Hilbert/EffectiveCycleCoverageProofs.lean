module

public import Other.AlgebraicGeometry.Cycle.ClassOnCycles

@[expose] public section

open AlgebraicGeometry
open scoped BigOperators

namespace HodgeLean.Foundations.Library.Hilbert

universe u

theorem effectiveCycleCoverage_of_zero_single_add_aux
    {M : Type*} (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (hzero : ∀ m, ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = 0)
    (hsingle : ∀ m (x : X m) (hx : Order.coheight x = d m),
      ∃ i, ∃ p : P i, ∃ h : π i p = m,
        (h ▸ cycle i p) = codimensionCycleSubgroup.single x hx 1)
    (hadd : ∀ m (a b : codimensionCycleSubgroup (X m) (d m)),
      (∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = a) →
      (∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = b) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = a + b)
    (m : M) (c : codimensionCycleSubgroup (X m) (d m)) (hc : ∀ x, 0 ≤ c x) :
    ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = c := by
  classical
  let coefficients := compactCycleToFinsupp c.val
  let term (x : X m) : codimensionCycleSubgroup (X m) (d m) :=
    if hx : Order.coheight x = d m then
      (coefficients x).toNat • codimensionCycleSubgroup.single x hx 1
    else 0
  have realizeTerm (x : X m) (hx : x ∈ coefficients.support) :
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = term x := by
    have hcodim : Order.coheight x = d m := c.property x (Finsupp.mem_support_iff.mp hx)
    dsimp only [term]
    rw [dif_pos hcodim]
    generalize (coefficients x).toNat = n
    induction n with
    | zero =>
      rw [zero_nsmul]
      exact hzero m
    | succ n ih =>
      rw [succ_nsmul]
      exact hadd m _ _ ih (hsingle m x hcodim)
  have realizeSum (s : Finset (X m)) (hs : s ⊆ coefficients.support) :
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = ∑ x ∈ s, term x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hzero m
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact hadd m _ _ (realizeTerm x (hs (Finset.mem_insert_self x s)))
        (ih (fun _ hy ↦ hs (Finset.mem_insert_of_mem hy)))
  have expansion : (∑ x ∈ coefficients.support, term x) = c := by
    apply codimensionCycleSubgroup.ext
    intro y
    let evaluate : codimensionCycleSubgroup (X m) (d m) →+ ℤ :=
      { toFun := fun a ↦ a y
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change evaluate (∑ x ∈ coefficients.support, term x) = c y
    rw [map_sum]
    have hoff (x : X m) (hxy : x ≠ y) : evaluate (term x) = 0 := by
      dsimp only [term]
      split
      · rename_i hcodim
        rw [map_nsmul]
        change (coefficients x).toNat • codimensionCycleSubgroup.single x hcodim 1 y = 0
        rw [codimensionCycleSubgroup.single_apply, if_neg (Ne.symm hxy), nsmul_zero]
      · exact map_zero evaluate
    by_cases hy : y ∈ coefficients.support
    · rw [Finset.sum_eq_single_of_mem y hy (fun x _ hxy ↦ hoff x hxy)]
      have hcodim : Order.coheight y = d m := c.property y (Finsupp.mem_support_iff.mp hy)
      dsimp only [term]
      rw [dif_pos hcodim, map_nsmul]
      change (coefficients y).toNat • codimensionCycleSubgroup.single y hcodim 1 y = c y
      rw [codimensionCycleSubgroup.single_same, nsmul_eq_mul, mul_one]
      exact Int.toNat_of_nonneg (hc y)
    · rw [Finset.sum_eq_zero (fun x hx ↦ hoff x (fun h ↦ hy (h ▸ hx)))]
      exact (Finsupp.notMem_support_iff.mp hy).symm
  rw [← expansion]
  exact realizeSum coefficients.support (fun _ hx ↦ hx)

#print axioms effectiveCycleCoverage_of_zero_single_add_aux

end HodgeLean.Foundations.Library.Hilbert
