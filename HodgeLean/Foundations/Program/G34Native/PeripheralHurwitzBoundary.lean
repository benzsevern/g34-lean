module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzAction
public import HodgeLean.Foundations.Program.G34Native.PeripheralAdjacentBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalPartition

@[expose] public section

/-! # Exact boundary preservation by adjacent Hurwitz substitutions -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Each adjacent Hurwitz substitution fixes the entire reversed free boundary word. -/
theorem peripheral_hurwitz_adjacent_boundary {n : ℕ} (i : Fin (n + 1)) :
    peripheralHurwitzHom i.castSucc i.succ
      (List.ofFn (FreeGroup.of : Fin (n + 2) → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin (n + 2) → _)).reverse.prod := by
  let L := (List.finRange (n + 2)).filter (fun k => decide (k < i.castSucc))
  let R := (List.finRange (n + 2)).filter (fun k => decide (i.succ < k))
  let f := peripheralHurwitzHom i.castSucc i.succ
  have hab : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hs : L ++ [i.castSucc, i.succ] ++ R = List.finRange (n + 2) := by
    have h := peripheral_interval_partition i.castSucc i.succ
      (le_of_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    rw [peripheral_adjacent_interval_filter] at h
    exact h
  have hout (k : Fin (n + 2)) (ha : k ≠ i.castSucc) (hb : k ≠ i.succ) :
      f (FreeGroup.of k) = FreeGroup.of k := by
    simp only [f, peripheralHurwitzHom, FreeGroup.lift_apply_of, ha, hb, ite_false]
  have hL : f (L.reverse.map FreeGroup.of).prod = (L.reverse.map FreeGroup.of).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk' : k < i.castSucc := by
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hk)).2
    exact hout k (ne_of_lt hk') (ne_of_lt
      (lt_trans hk' (show i.castSucc < i.succ from Fin.castSucc_lt_succ)))
  have hR : f (R.reverse.map FreeGroup.of).prod = (R.reverse.map FreeGroup.of).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk' : i.succ < k := by
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hk)).2
    exact hout k (ne_of_gt (lt_trans (show i.castSucc < i.succ from Fin.castSucc_lt_succ) hk'))
      (ne_of_gt hk')
  have hpair : f (FreeGroup.of i.succ * FreeGroup.of i.castSucc) =
      FreeGroup.of i.succ * FreeGroup.of i.castSucc := by
    simp only [f, map_mul, peripheralHurwitzHom, FreeGroup.lift_apply_of, hab.symm,
      ite_false, ite_true]
    group
  have hB : (List.ofFn (FreeGroup.of : Fin (n + 2) → _)).reverse.prod =
      (R.reverse.map FreeGroup.of).prod * (FreeGroup.of i.succ * FreeGroup.of i.castSucc) *
        (L.reverse.map FreeGroup.of).prod := by
    rw [List.ofFn_eq_map, ← hs]
    simp [List.map_reverse, List.map_append, List.prod_append, mul_assoc]
  change f _ = _
  rw [hB, map_mul, map_mul, hR, hpair, hL]

/-- Boundary preservation is independent of the chosen representation of adjacent indices. -/
theorem peripheral_hurwitz_boundary {n : ℕ} (a b : Fin n)
    (hab : b.val = a.val + 1) :
    peripheralHurwitzHom a b (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ m =>
      cases m with
      | zero => omega
      | succ k =>
          let i : Fin (k + 1) := ⟨a.val, by omega⟩
          have hia : i.castSucc = a := Fin.ext rfl
          have hib : i.succ = b := Fin.ext (by change a.val + 1 = b.val; exact hab.symm)
          simpa only [hia, hib] using peripheral_hurwitz_adjacent_boundary i

end HodgeLean.Foundations.Program.G34Native
