module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! # A finite ordered Koszul contracting calculation -/
noncomputable section
open scoped BigOperators
namespace HodgeLean.Foundations.Library.Hilbert
section
variable {ι R M : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]
    [AddCommGroup M] [Module R M]

/-- The orientation sign for a vertex relative to a finite ordered set. -/
def finiteCechSign (S : Finset ι) (j : ι) : R := (-1) ^ (S.filter (· < j)).card

theorem finiteCechSign_sq (S : Finset ι) (j : ι) :
    finiteCechSign (R := R) S j * finiteCechSign S j = 1 := by
  rw [finiteCechSign, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]

theorem finiteCechSign_erase_self (S : Finset ι) (j : ι) :
    finiteCechSign (R := R) (S.erase j) j = finiteCechSign S j := by
  unfold finiteCechSign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp only [Finset.mem_filter,
    lt_self_iff_false, and_false, not_false_eq_true])]

theorem finiteCechSign_insert_self (S : Finset ι) (j : ι) :
    finiteCechSign (R := R) (insert j S) j = finiteCechSign S j := by
  unfold finiteCechSign
  rw [Finset.filter_insert, ite_eq_right (lt_irrefl j)]

/-- The off-diagonal incidence signs cancel in the two orders of insertion
and deletion. -/
theorem finiteCechSign_exchange (S : Finset ι) (k j : ι) (hk : k ∈ S) (hj : j ∉ S) :
    finiteCechSign (R := R) S k * finiteCechSign (S.erase k) j =
      -(finiteCechSign S j * finiteCechSign (insert j S) k) := by
  have hkj : k ≠ j := fun h => hj (h ▸ hk)
  let P := (S.filter (· < j)).card
  let Q := (S.filter (· < k)).card
  have herase : ((S.erase k).filter (· < j)).card = P - (if k < j then 1 else 0) := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hk, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp only [Finset.mem_filter, not_and]; exact fun _ => h)]
      exact (Nat.sub_zero _).symm
  have hins : ((insert j S).filter (· < k)).card = Q + (if j < k then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1)]
    · exact (Nat.add_zero _).symm
  have hpos : (if k < j then 1 else 0) ≤ P := by
    split_ifs with h
    · exact Finset.one_le_card.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩⟩
    · exact Nat.zero_le _
  have htri : (if k < j then (1 : ℕ) else 0) + (if j < k then 1 else 0) = 1 := by
    rcases lt_or_gt_of_ne hkj with h | h
    · simp only [h, ite_true, not_lt_of_ge h.le, ite_false, add_zero]
    · simp only [h, ite_true, not_lt_of_ge h.le, ite_false, zero_add]
  unfold finiteCechSign
  rw [herase, hins, ← pow_add, ← pow_add]
  change (-1 : R) ^ (Q + (P - (if k < j then 1 else 0))) =
    -((-1 : R) ^ (P + (Q + (if j < k then 1 else 0))))
  rw [show P + (Q + (if j < k then 1 else 0)) =
      Q + (P - (if k < j then 1 else 0)) + 1 by omega, pow_succ]
  ring

/-- The numerator Koszul coboundary on finite coordinate sets. -/
def finiteCechKoszulD (a : ι → R) (f : Finset ι → M) (S : Finset ι) : M :=
  ∑ j ∈ S, (finiteCechSign S j * a j) • f (S.erase j)

/-- The finite insertion contraction with specified scalar coefficients. -/
def finiteCechKoszulH (b : ι → R) (f : Finset ι → M) (S : Finset ι) : M :=
  ∑ j ∈ Finset.univ \ S, (finiteCechSign S j * b j) • f (insert j S)

/-- Checked: insertion contracts the numerator Koszul differential by the
scalar sum of the coordinate-coefficient products. This formula includes the
empty set, hence the augmented degree-zero term.
Source: Hartshorne III.4, the finite distinguished-open Čech contracting calculation. -/
theorem finiteCechKoszul_contract (a b : ι → R) (f : Finset ι → M) (S : Finset ι) :
    finiteCechKoszulD a (finiteCechKoszulH b f) S +
      finiteCechKoszulH b (finiteCechKoszulD a f) S =
      (∑ j, a j * b j) • f S := by
  classical
  have hd : finiteCechKoszulD a (finiteCechKoszulH b f) S =
      (∑ k ∈ S, (a k * b k) • f S) +
        ∑ k ∈ S, ∑ j ∈ Finset.univ \ S,
          (finiteCechSign S k * a k * (finiteCechSign (S.erase k) j * b j)) •
            f (insert j (S.erase k)) := by
    unfold finiteCechKoszulD finiteCechKoszulH
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have he : Finset.univ \ S.erase k = insert k (Finset.univ \ S) := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert]
      tauto
    rw [he, Finset.sum_insert (by simpa only [Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_not] using hk), Finset.insert_erase hk, smul_add, Finset.smul_sum,
      smul_smul, finiteCechSign_erase_self]
    congr 1
    · congr 1
      calc
        _ = (finiteCechSign (R := R) S k * finiteCechSign S k) * (a k * b k) := by ring
        _ = _ := by rw [finiteCechSign_sq, one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
  have hh : finiteCechKoszulH b (finiteCechKoszulD a f) S =
      (∑ j ∈ Finset.univ \ S, (a j * b j) • f S) +
        ∑ j ∈ Finset.univ \ S, ∑ k ∈ S,
          (finiteCechSign S j * b j * (finiteCechSign (insert j S) k * a k)) •
            f (insert j (S.erase k)) := by
    unfold finiteCechKoszulH finiteCechKoszulD
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjs : j ∉ S := (Finset.mem_sdiff.mp hj).2
    rw [Finset.sum_insert hjs, Finset.erase_insert hjs, smul_add, Finset.smul_sum,
      smul_smul, finiteCechSign_insert_self]
    congr 1
    · congr 1
      calc
        _ = (finiteCechSign (R := R) S j * finiteCechSign S j) * (a j * b j) := by ring
        _ = _ := by rw [finiteCechSign_sq, one_mul]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≠ j := fun h => hjs (h ▸ hk)
      rw [Finset.erase_insert_of_ne hkj.symm, smul_smul]
  rw [hd, hh]
  have hoff : (∑ k ∈ S, ∑ j ∈ Finset.univ \ S,
      (finiteCechSign S k * a k * (finiteCechSign (S.erase k) j * b j)) •
        f (insert j (S.erase k))) =
      -(∑ j ∈ Finset.univ \ S, ∑ k ∈ S,
        (finiteCechSign S j * b j * (finiteCechSign (insert j S) k * a k)) •
          f (insert j (S.erase k))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← neg_smul]
    congr 1
    calc
      _ = (finiteCechSign (R := R) S k * finiteCechSign (S.erase k) j) * (a k * b j) := by ring
      _ = _ := by rw [finiteCechSign_exchange S k j hk (Finset.mem_sdiff.mp hj).2]; ring
  rw [hoff]
  have hdiag : (∑ k ∈ S, (a k * b k) • f S) +
      (∑ j ∈ Finset.univ \ S, (a j * b j) • f S) = (∑ j, a j * b j) • f S := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), ← Finset.sum_smul]
  calc
    _ = (∑ k ∈ S, (a k * b k) • f S) + (∑ j ∈ Finset.univ \ S, (a j * b j) • f S) := by abel
    _ = _ := hdiag

#print axioms finiteCechSign
#print axioms finiteCechSign_sq
#print axioms finiteCechSign_erase_self
#print axioms finiteCechSign_insert_self
#print axioms finiteCechSign_exchange
#print axioms finiteCechKoszulD
#print axioms finiteCechKoszulH
#print axioms finiteCechKoszul_contract
end
end HodgeLean.Foundations.Library.Hilbert
