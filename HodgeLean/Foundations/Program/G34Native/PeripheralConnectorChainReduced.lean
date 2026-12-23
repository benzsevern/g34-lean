module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConnectorChains

@[expose] public section

/-! # A reduced connector chain retaining every positive middle letter -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The literal bridge between two retained positive middle letters. -/
def peripheralMiddleBridge {α : Type*} [DecidableEq α]
    (p q : FreeGroup α × α) : List (α × Bool) :=
  [(p.2, true)] ++ (p.1⁻¹ * q.1).toWord ++ [(q.2, true)]

/-- Reduced neighboring bridges and the protected terminal conjugator give a
reduced chain starting at its first positive middle letter. -/
theorem peripheral_connector_chain_reduced {α : Type*} [DecidableEq α]
    (l : List (FreeGroup α × α)) (c : FreeGroup α) (a : α)
    (hlast : ∀ p ∈ (c, a) :: l, ∀ b, p.1.toWord.getLast? ≠ some (p.2, b))
    (hbridge : ((c, a) :: l).IsChain
      (fun p q => FreeGroup.IsReduced (peripheralMiddleBridge p q))) :
    FreeGroup.IsReduced ([(a, true)] ++ peripheralConnectorWord c l) := by
  revert c a
  induction l with
  | nil =>
      intro c a hlast _
      have hf := FreeGroup.isReduced_toWord (x := c * FreeGroup.of a * c⁻¹)
      rw [peripheral_conjugate_reduced_word a c (hlast (c, a) (by simp)),
        List.append_assoc] at hf
      exact hf.right_of_append
  | cons p l ih =>
      rcases p with ⟨d, b⟩
      intro c a hlast hbridge
      have hb := (List.isChain_cons_cons.mp hbridge).1
      have ht := (List.isChain_cons_cons.mp hbridge).2
      have hi := ih d b (fun p hp => hlast p (by simp [hp])) ht
      change FreeGroup.IsReduced (([(a, true)] ++ (c⁻¹ * d).toWord) ++ [(b, true)]) at hb
      have hj := FreeGroup.IsReduced.append_overlap hb hi (by simp : [(b, true)] ≠ [])
      simpa only [peripheralConnectorWord, List.append_assoc] using hj

/-- Adding the first retained conjugator preserves the reduced chain. -/
theorem peripheral_full_connector_chain_reduced {α : Type*} [DecidableEq α]
    (l : List (FreeGroup α × α)) (c : FreeGroup α) (a : α)
    (hlast : ∀ p ∈ (c, a) :: l, ∀ b, p.1.toWord.getLast? ≠ some (p.2, b))
    (hbridge : ((c, a) :: l).IsChain
      (fun p q => FreeGroup.IsReduced (peripheralMiddleBridge p q))) :
    FreeGroup.IsReduced (c.toWord ++ [(a, true)] ++ peripheralConnectorWord c l) := by
  have hf := FreeGroup.isReduced_toWord (x := c * FreeGroup.of a * c⁻¹)
  rw [peripheral_conjugate_reduced_word a c (hlast (c, a) (by simp))] at hf
  have hi := peripheral_connector_chain_reduced l c a hlast hbridge
  exact FreeGroup.IsReduced.append_overlap hf.left_of_append hi (by simp)

end HodgeLean.Foundations.Program.G34Native
