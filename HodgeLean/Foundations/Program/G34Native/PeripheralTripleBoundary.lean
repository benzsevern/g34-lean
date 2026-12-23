module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAdjacentBoundary

@[expose] public section

/-! # The retained three-puncture interval boundary -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Three consecutive indices retain exactly their increasing list in the filter. -/
theorem peripheral_triple_interval_filter {r : ℕ} (a b c : Fin r)
    (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    (List.finRange r).filter (fun k => a ≤ k ∧ k ≤ c) = [a, b, c] := by
  have hneab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hneac : a ≠ c := by intro h; have := congrArg Fin.val h; omega
  have hnebc : b ≠ c := by intro h; have := congrArg Fin.val h; omega
  have hleab : a ≤ b := by change a.val ≤ b.val; omega
  have hlebc : b ≤ c := by change b.val ≤ c.val; omega
  have hleac : a ≤ c := le_trans hleab hlebc
  have hp : List.Perm ((List.finRange r).filter (fun k => a ≤ k ∧ k ≤ c)) [a, b, c] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (by simp [hneab, hneac, hnebc])).mpr
    intro k
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hk
      by_cases hka : k = a
      · exact Or.inl hka
      · by_cases hkb : k = b
        · exact Or.inr (Or.inl hkb)
        · right; right
          apply Fin.ext
          have hka' : k.val ≠ a.val := fun h => hka (Fin.ext h)
          have hkb' : k.val ≠ b.val := fun h => hkb (Fin.ext h)
          have h₁ : a.val ≤ k.val := hk.1
          have h₂ : k.val ≤ c.val := hk.2
          omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨le_rfl, hleac⟩
      · exact ⟨hleab, hlebc⟩
      · exact ⟨hleac, le_rfl⟩
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun i j _ _ hij hji =>
    Fin.ext (Nat.le_antisymm (show i.val ≤ j.val from hij) hji)) _ _ hp
  · exact (List.pairwise_le_finRange _).filter _
  · simp [hleab, hleac, hlebc]

/-- The boundary of three consecutive punctures retains their reversed order. -/
theorem peripheral_triple_interval_product {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a b c : Fin r)
    (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    peripheralIntervalProduct δ a c = δ c * δ b * δ a := by
  unfold peripheralIntervalProduct
  rw [peripheral_triple_interval_filter a b c hab hbc]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one]

end HodgeLean.Foundations.Program.G34Native
