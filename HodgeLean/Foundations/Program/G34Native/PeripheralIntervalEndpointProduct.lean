module

public import HodgeLean.Foundations.Program.G34Native.PeripheralOrderedSplit
public import Mathlib.Data.List.FinRange
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Extending an ordered interval by one retained endpoint -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Appending the next endpoint retains the increasing filtered interval literally. -/
theorem peripheral_interval_filter_succ {r : ℕ} (a b c : Fin r)
    (hab : a ≤ b) (hbc : c.val = b.val + 1) :
    (List.finRange r).filter (fun j => a ≤ j ∧ j ≤ b) ++ [c] =
      (List.finRange r).filter (fun j => a ≤ j ∧ j ≤ c) := by
  have hle : b < c := by change b.val < c.val; omega
  let l := (List.finRange r).filter (fun j => decide (a ≤ j ∧ j ≤ c))
  have hlo : l.filter (fun j => decide (j ≤ b)) =
      (List.finRange r).filter (fun j => a ≤ j ∧ j ≤ b) := by
    dsimp only [l]
    simp only [List.filter_filter]
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, le_trans h.2 hle.le⟩
  have hhi : l.filter (fun j => decide (¬j ≤ b)) = [c] := by
    have hp : List.Perm (l.filter (fun j => decide (¬j ≤ b))) [c] := by
      apply (List.perm_ext_iff_of_nodup (((List.nodup_finRange r).filter _).filter _)
        (List.nodup_singleton c)).mpr
      intro j
      simp only [l, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_singleton]
      constructor
      · intro h
        apply Fin.ext
        have h₁ : j.val ≤ c.val := h.1.2
        have h₂ : ¬j.val ≤ b.val := h.2
        omega
      · rintro rfl
        exact ⟨⟨le_trans hab hle.le, le_rfl⟩, not_le.mpr hle⟩
    simpa only [List.perm_singleton] using hp
  have hs := peripheral_ordered_filter_split l ((List.pairwise_le_finRange r).filter _)
    (fun j => j ≤ b) (fun _ _ hxy hy => le_trans hxy hy)
  rw [hlo, hhi] at hs
  exact hs

/-- Adjoining the next endpoint places its generator at the left of the reversed boundary. -/
theorem peripheral_interval_product_succ {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a b c : Fin r) (hab : a ≤ b) (hbc : c.val = b.val + 1) :
    peripheralIntervalProduct δ a c = δ c * peripheralIntervalProduct δ a b := by
  unfold peripheralIntervalProduct
  rw [← peripheral_interval_filter_succ a b c hab hbc, List.reverse_append,
    List.map_append, List.prod_append]
  simp

/-- Membership in an interval extended by one endpoint has exactly two retained cases. -/
theorem peripheral_interval_membership_succ {r : ℕ} (a b c j : Fin r)
    (hab : a ≤ b) (hbc : c.val = b.val + 1) :
    (a ≤ j ∧ j ≤ c) ↔ (a ≤ j ∧ j ≤ b) ∨ j = c := by
  simp only [Fin.le_def, Fin.ext_iff]
  have hab' : a.val ≤ b.val := hab
  omega

/-- Prepending the previous endpoint retains the increasing interval filter. -/
theorem peripheral_interval_filter_pred {r : ℕ} (a b c : Fin r)
    (hbc : b ≤ c) (hab : b.val = a.val + 1) :
    [a] ++ (List.finRange r).filter (fun j => b ≤ j ∧ j ≤ c) =
      (List.finRange r).filter (fun j => a ≤ j ∧ j ≤ c) := by
  have hlt : a < b := by change a.val < b.val; omega
  let l := (List.finRange r).filter (fun j => decide (a ≤ j ∧ j ≤ c))
  have hlo : l.filter (fun j => decide (j ≤ a)) = [a] := by
    have hp : List.Perm (l.filter (fun j => decide (j ≤ a))) [a] := by
      apply (List.perm_ext_iff_of_nodup (((List.nodup_finRange r).filter _).filter _)
        (List.nodup_singleton a)).mpr
      intro j
      simp only [l, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_singleton]
      constructor
      · intro h
        exact le_antisymm h.2 h.1.1
      · rintro rfl
        exact ⟨⟨le_rfl, le_trans hlt.le hbc⟩, le_rfl⟩
    simpa only [List.perm_singleton] using hp
  have hhi : l.filter (fun j => decide (¬j ≤ a)) =
      (List.finRange r).filter (fun j => b ≤ j ∧ j ≤ c) := by
    dsimp only [l]
    simp only [List.filter_filter]
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.le_def]
    omega
  have hs := peripheral_ordered_filter_split l ((List.pairwise_le_finRange r).filter _)
    (fun j => j ≤ a) (fun _ _ hxy hy => le_trans hxy hy)
  rw [hlo, hhi] at hs
  exact hs

/-- Prepending the previous endpoint places its generator at the right of the reversed boundary. -/
theorem peripheral_interval_product_pred {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a b c : Fin r) (hbc : b ≤ c) (hab : b.val = a.val + 1) :
    peripheralIntervalProduct δ a c = peripheralIntervalProduct δ b c * δ a := by
  unfold peripheralIntervalProduct
  rw [← peripheral_interval_filter_pred a b c hbc hab, List.reverse_append,
    List.map_append, List.prod_append]
  simp

end HodgeLean.Foundations.Program.G34Native
