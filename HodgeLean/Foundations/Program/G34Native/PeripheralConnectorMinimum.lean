module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConnectorChainAlgebra
public import HodgeLean.Foundations.Program.G34Native.PeripheralConnectorChainReduced

@[expose] public section

/-! # Minimum product length forces trivial conjugators in a protected chain -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- If all positive middle letters survive and the product has only their total
length, every retained conjugator is the identity. -/
theorem peripheral_connector_chain_minimum {α : Type*} [DecidableEq α]
    (l : List (FreeGroup α × α))
    (hlast : ∀ p ∈ l, ∀ b, p.1.toWord.getLast? ≠ some (p.2, b))
    (hbridge : l.IsChain (fun p q => FreeGroup.IsReduced (peripheralMiddleBridge p q)))
    (hnorm : FreeGroup.norm (l.map (fun p => p.1 * FreeGroup.of p.2 * p.1⁻¹)).prod = l.length) :
    ∀ p ∈ l, p.1 = 1 := by
  cases l with
  | nil => simp
  | cons p l =>
      rcases p with ⟨c, a⟩
      have hr := peripheral_full_connector_chain_reduced l c a hlast hbridge
      have hvalue : FreeGroup.mk (c.toWord ++ [(a, true)] ++ peripheralConnectorWord c l) =
          (((c, a) :: l).map (fun p => p.1 * FreeGroup.of p.2 * p.1⁻¹)).prod := by
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
          peripheral_connector_word_value]
        change c * FreeGroup.of a * (c⁻¹ * _) = _
        simp only [List.map_cons, List.prod_cons]
        group
      have hw : ((((c, a) :: l).map (fun p => p.1 * FreeGroup.of p.2 * p.1⁻¹)).prod).toWord =
          c.toWord ++ [(a, true)] ++ peripheralConnectorWord c l := by
        rw [← hvalue, FreeGroup.toWord_mk, hr.reduce_eq]
      unfold FreeGroup.norm at hnorm
      rw [hw, List.length_append, List.length_append, List.length_singleton,
        peripheral_connector_word_length, List.length_cons] at hnorm
      have he : peripheralConnectorExcess c l = 0 := by omega
      obtain ⟨hc, ht⟩ := peripheral_connector_excess_zero c l he
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hc
      · exact ht p hp

end HodgeLean.Foundations.Program.G34Native
