module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBraidSquareFactorization

@[expose] public section

/-! # Finite descending tails for adjacent involutions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual descending product from index `m - 1` through index `k`. -/
def peripheralCoxeterTail {G : Type*} [Group G] (s : ℕ → G) : ℕ → ℕ → G
  | 0, _ => 1
  | m + 1, k => if k ≤ m then s m * peripheralCoxeterTail s m k else 1

/-- A tail starting beyond its last index is the identity. -/
theorem peripheral_coxeter_tail_empty {G : Type*} [Group G] (s : ℕ → G)
    {m k : ℕ} (h : m ≤ k) : peripheralCoxeterTail s m k = 1 := by
  cases m with
  | zero => rfl
  | succ m => simp only [peripheralCoxeterTail, if_neg (by omega : ¬k ≤ m)]

/-- Appending the next lower index extends the literal descending product. -/
theorem peripheral_coxeter_tail_extend {G : Type*} [Group G] (s : ℕ → G)
    {m k : ℕ} (h : k < m) :
    peripheralCoxeterTail s m (k + 1) * s k = peripheralCoxeterTail s m k := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hkm : k = m
      · subst k
        rw [peripheral_coxeter_tail_empty s (by omega), one_mul]
        simp only [peripheralCoxeterTail, le_refl, if_true]
        rw [peripheral_coxeter_tail_empty s (le_refl _), mul_one]
      · have hk : k < m := by omega
        simp only [peripheralCoxeterTail, if_pos (by omega : k + 1 ≤ m),
          if_pos (by omega : k ≤ m), mul_assoc, ih hk]

/-- An involution at the lower endpoint cancels that endpoint of the tail. -/
theorem peripheral_coxeter_tail_cancel {G : Type*} [Group G] (s : ℕ → G)
    {m k : ℕ} (h : k < m) (hs : s k * s k = 1) :
    peripheralCoxeterTail s m k * s k = peripheralCoxeterTail s m (k + 1) := by
  rw [← peripheral_coxeter_tail_extend s h, mul_assoc, hs, mul_one]

/-- A generator at distance at least two from every retained index commutes
with the entire descending tail. -/
theorem peripheral_coxeter_tail_commute {G : Type*} [Group G] (s : ℕ → G)
    {m k i : ℕ} (h : ∀ j, k ≤ j → j < m → Commute (s i) (s j)) :
    Commute (s i) (peripheralCoxeterTail s m k) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
      simp only [peripheralCoxeterTail]
      split
      · next hkm =>
          exact (h m hkm (by omega)).mul_right (ih (fun j hj hju => h j hj (by omega)))
      · exact Commute.one_right _

end HodgeLean.Foundations.Program.G34Native
