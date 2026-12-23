module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConnectorShortening

@[expose] public section

/-! # Retained middle letters separated by reduced connectors -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The connectors between successive conjugator positions, ending at the identity. -/
def peripheralConnectorWord {α : Type*} [DecidableEq α] (c : FreeGroup α) :
    List (FreeGroup α × α) → List (α × Bool)
  | [] => FreeGroup.invRev c.toWord
  | (d, b) :: l => (c⁻¹ * d).toWord ++ [(b, true)] ++ peripheralConnectorWord d l

/-- The total length contributed by the connectors and the terminal conjugator. -/
def peripheralConnectorExcess {α : Type*} [DecidableEq α] (c : FreeGroup α) :
    List (FreeGroup α × α) → ℕ
  | [] => FreeGroup.norm c
  | (d, _) :: l => FreeGroup.norm (c⁻¹ * d) + peripheralConnectorExcess d l

/-- Connector words retain one middle letter for each later conjugate. -/
theorem peripheral_connector_word_length {α : Type*} [DecidableEq α]
    (c : FreeGroup α) (l : List (FreeGroup α × α)) :
    (peripheralConnectorWord c l).length = l.length + peripheralConnectorExcess c l := by
  induction l generalizing c with
  | nil => simp [peripheralConnectorWord, peripheralConnectorExcess, FreeGroup.norm]
  | cons p l ih =>
      rcases p with ⟨d, b⟩
      simp only [peripheralConnectorWord, peripheralConnectorExcess, List.length_append,
        List.length_singleton, List.length_cons, List.length_nil, ih, FreeGroup.norm]
      omega

end HodgeLean.Foundations.Program.G34Native
