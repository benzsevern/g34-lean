module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Boundaries of adjacent intervals -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The ordered filter for adjacent indices retains exactly those two indices. -/
theorem peripheral_adjacent_interval_filter {n : ℕ} (i : Fin (n + 1)) :
    (List.finRange (n + 2)).filter (fun k => i.castSucc ≤ k ∧ k ≤ i.succ) =
      [i.castSucc, i.succ] := by
  have hp : List.Perm ((List.finRange (n + 2)).filter (fun k => i.castSucc ≤ k ∧ k ≤ i.succ))
      [i.castSucc, i.succ] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (by simp [Fin.castSucc_lt_succ.ne])).mpr
    intro k
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      by_cases hki : k = i.castSucc
      · exact Or.inl hki
      · right
        apply Fin.ext
        have hne : k.val ≠ i.val := fun he => hki (Fin.ext he)
        change k.val = i.val + 1
        have h₁ : i.val ≤ k.val := h.1
        have h₂ : k.val ≤ i.val + 1 := h.2
        omega
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, le_of_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ)⟩
      · exact ⟨le_of_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ), le_rfl⟩
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ hab hba =>
    Fin.ext (Nat.le_antisymm (show a.val ≤ b.val from hab) hba)) _ _ hp
  · exact (List.pairwise_le_finRange _).filter _
  · simp [le_of_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ)]

/-- A two-puncture interval has the right generator followed by the left generator. -/
theorem peripheral_adjacent_interval_product {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a b : Fin r) (hab : b.val = a.val + 1) :
    peripheralIntervalProduct δ a b = δ b * δ a := by
  cases r with
  | zero => exact Fin.elim0 a
  | succ m =>
      cases m with
      | zero => omega
      | succ n =>
          let i : Fin (n + 1) := ⟨a.val, by omega⟩
          have hia : i.castSucc = a := Fin.ext rfl
          have hib : i.succ = b := Fin.ext (by change a.val + 1 = b.val; exact hab.symm)
          unfold peripheralIntervalProduct
          rw [← hia, ← hib, peripheral_adjacent_interval_filter]
          simp

end HodgeLean.Foundations.Program.G34Native
