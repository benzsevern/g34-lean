module

public import HodgeLean.Foundations.Program.G34Native.PeripheralOrderedSplit
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The three consecutive pieces of an interval cut -/

set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- The interval filter is a consecutive block in the ordered finite index list. -/
theorem peripheral_interval_partition {r : ℕ} (a b : Fin r) (hab : a ≤ b) :
    (List.finRange r).filter (fun j => decide (j < a)) ++
      (List.finRange r).filter (fun j => decide (a ≤ j ∧ j ≤ b)) ++
      (List.finRange r).filter (fun j => decide (b < j)) = List.finRange r := by
  let l := List.finRange r
  have h₁ : l.filter (fun j => decide (j < a)) ++
      l.filter (fun j => decide (a ≤ j)) = l := by
    simpa only [not_lt] using peripheral_ordered_filter_split l
      (List.pairwise_le_finRange r) (fun j => j < a)
      (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  have h₂ : (l.filter (fun j => decide (a ≤ j))).filter (fun j => decide (j ≤ b)) ++
      (l.filter (fun j => decide (a ≤ j))).filter (fun j => decide (b < j)) =
      l.filter (fun j => decide (a ≤ j)) := by
    simpa only [not_le] using peripheral_ordered_filter_split _
      ((List.pairwise_le_finRange r).filter _) (fun j => j ≤ b)
      (fun _ _ hxy hy => le_trans hxy hy)
  have hm : (l.filter (fun j => decide (a ≤ j))).filter (fun j => decide (j ≤ b)) =
      l.filter (fun j => decide (a ≤ j ∧ j ≤ b)) := by
    simp only [List.filter_filter]
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact and_comm
  have hs : (l.filter (fun j => decide (a ≤ j))).filter (fun j => decide (b < j)) =
      l.filter (fun j => decide (b < j)) := by
    simp only [List.filter_filter]
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact And.left
    · intro h; exact ⟨h, le_trans hab (le_of_lt h)⟩
  rw [hm, hs] at h₂
  rw [List.append_assoc, h₂]
  exact h₁

end HodgeLean.Foundations.Program.G34Native
