module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCoxeterTails

@[expose] public section

/-! # Moving adjacent generators through descending tails -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The braid and distant commutation relations move an interior generator
through a descending tail, reducing its retained index by one. -/
theorem peripheral_coxeter_tail_slide {G : Type*} [Group G] (s : ℕ → G) (N : ℕ)
    (hb : ∀ j, j + 1 < N → s (j + 1) * s j * s (j + 1) = s j * s (j + 1) * s j)
    (hc : ∀ j l, j < N → l < N → j + 1 < l → Commute (s j) (s l))
    {m k i : ℕ} (hm : m ≤ N) (hki : k < i) (hi : i < m) :
    peripheralCoxeterTail s m k * s i = s (i - 1) * peripheralCoxeterTail s m k := by
  induction m with
  | zero => omega
  | succ m ih =>
      have hkm : k ≤ m := by omega
      rw [peripheralCoxeterTail, if_pos hkm]
      by_cases him : i = m
      · subst i
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hkj : k ≤ j := by omega
        rw [peripheralCoxeterTail, if_pos hkj]
        have ht : Commute (s (j + 1)) (peripheralCoxeterTail s j k) :=
          peripheral_coxeter_tail_commute s (fun l _ hl =>
            (hc l (j + 1) (by omega) (by omega) (by omega)).symm)
        have hbraid := hb j (by omega)
        calc
          s (j + 1) * (s j * peripheralCoxeterTail s j k) * s (j + 1) =
              (s (j + 1) * s j * s (j + 1)) * peripheralCoxeterTail s j k := by
                rw [mul_assoc, mul_assoc, ht.eq.symm]
                group
          _ = (s j * s (j + 1) * s j) * peripheralCoxeterTail s j k := by rw [hbraid]
          _ = s j * (s (j + 1) * (s j * peripheralCoxeterTail s j k)) := by group
      · have him' : i < m := by omega
        have hr := ih (by omega) him'
        have hc' := hc (i - 1) m (by omega) (by omega) (by omega)
        calc
          s m * peripheralCoxeterTail s m k * s i =
              s m * (peripheralCoxeterTail s m k * s i) := by group
          _ = s m * (s (i - 1) * peripheralCoxeterTail s m k) := by rw [hr]
          _ = s (i - 1) * (s m * peripheralCoxeterTail s m k) := by rw [← mul_assoc, hc'.eq.symm, mul_assoc]

end HodgeLean.Foundations.Program.G34Native
