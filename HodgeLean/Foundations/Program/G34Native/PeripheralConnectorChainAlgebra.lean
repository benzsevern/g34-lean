module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConnectorChains

@[expose] public section

/-! # The group value and zero excess of a retained connector chain -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Zero connector excess forces every retained conjugator to be the identity. -/
theorem peripheral_connector_excess_zero {α : Type*} [DecidableEq α]
    (c : FreeGroup α) (l : List (FreeGroup α × α))
    (h : peripheralConnectorExcess c l = 0) : c = 1 ∧ ∀ p ∈ l, p.1 = 1 := by
  induction l generalizing c with
  | nil =>
      exact ⟨FreeGroup.norm_eq_zero.mp h, by simp⟩
  | cons p l ih =>
      rcases p with ⟨d, b⟩
      change FreeGroup.norm (c⁻¹ * d) + peripheralConnectorExcess d l = 0 at h
      obtain ⟨hn, ht⟩ := Nat.add_eq_zero_iff.mp h
      obtain ⟨hd, hl⟩ := ih d ht
      have hcd : c = d := inv_mul_eq_one.mp (FreeGroup.norm_eq_zero.mp hn)
      refine ⟨hcd.trans hd, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hd
      · exact hl p hp

/-- The connector word has the exact group value obtained by telescoping the
successive conjugator positions. -/
theorem peripheral_connector_word_value {α : Type*} [DecidableEq α]
    (c : FreeGroup α) (l : List (FreeGroup α × α)) :
    FreeGroup.mk (peripheralConnectorWord c l) = c⁻¹ *
      (l.map (fun p => p.1 * FreeGroup.of p.2 * p.1⁻¹)).prod := by
  induction l generalizing c with
  | nil =>
      simp only [peripheralConnectorWord, ← FreeGroup.inv_mk, FreeGroup.mk_toWord,
        List.map_nil, List.prod_nil, mul_one]
  | cons p l ih =>
      rcases p with ⟨d, b⟩
      simp only [peripheralConnectorWord, List.map_cons, List.prod_cons]
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, ih]
      change (c⁻¹ * d) * FreeGroup.of b * (d⁻¹ * _) = _
      group

end HodgeLean.Foundations.Program.G34Native
