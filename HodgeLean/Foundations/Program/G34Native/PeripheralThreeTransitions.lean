module

public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeStates
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreePureClosure

@[expose] public section

/-! # Local pure factors in the six three-strand state transitions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every positive section transition differs from its retained permutation
section by an element of the stable pure subgroup. -/
theorem peripheral_three_positive_transition {G : Type*} [Group G]
    (H : Subgroup G) (a b : G) (h : a * b * a = b * a * b)
    (ha : a * a ∈ H) (hb : b * b ∈ H)
    (hc : ∀ x ∈ H, a * x * a⁻¹ ∈ H ∧ b * x * b⁻¹ ∈ H)
    (side : Bool) (q : PeripheralThreeState) :
    (if side then b else a) * q.value a b * ((q.step side).value a b)⁻¹ ∈ H := by
  cases side
  · cases q
    · convert H.one_mem using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert ha using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert H.one_mem using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert ha using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert H.one_mem using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert ha using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
  · cases q
    · convert H.one_mem using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert H.one_mem using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · convert hb using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · change b * (a * b) * (a * b * a)⁻¹ ∈ H
      rw [← mul_assoc b a b, ← h, mul_inv_cancel]
      exact H.one_mem
    · convert hb using 1 <;> dsimp [PeripheralThreeState.step, PeripheralThreeState.value] <;> group
    · change b * (a * b * a) * (a * b)⁻¹ ∈ H
      have heq : b * (a * b * a) * (a * b)⁻¹ = a * (b * (a * a) * b⁻¹) * a⁻¹ := by
        calc
          _ = (b * a * b) * a * b⁻¹ * a⁻¹ := by group
          _ = (a * b * a) * a * b⁻¹ * a⁻¹ :=
            congrArg (fun x => x * a * b⁻¹ * a⁻¹) h.symm
          _ = _ := by group
      rw [heq]
      exact (hc _ (hc _ ha).2).1

/-- The same permutation transition retains a pure factor for either sign. -/
theorem peripheral_three_signed_transition {G : Type*} [Group G]
    (H : Subgroup G) (a b : G) (h : a * b * a = b * a * b)
    (ha : a * a ∈ H) (hb : b * b ∈ H)
    (hc : ∀ x ∈ H, a * x * a⁻¹ ∈ H ∧ b * x * b⁻¹ ∈ H)
    (side negative : Bool) (q : PeripheralThreeState) :
    (if negative then (if side then b else a)⁻¹ else (if side then b else a)) *
      q.value a b * ((q.step side).value a b)⁻¹ ∈ H := by
  let g := if side then b else a
  have hp := peripheral_three_positive_transition H a b h ha hb hc side q
  cases negative
  · exact hp
  · change g⁻¹ * q.value a b * ((q.step side).value a b)⁻¹ ∈ H
    have hg : g * g ∈ H := by cases side; exact ha; exact hb
    have heq : g⁻¹ * q.value a b * ((q.step side).value a b)⁻¹ =
        (g * g)⁻¹ * (g * q.value a b * ((q.step side).value a b)⁻¹) := by group
    rw [heq]
    exact H.mul_mem (H.inv_mem hg) hp

/-- Both signed letters normalize a subgroup stable under the two positive letters
and containing their squares. -/
theorem peripheral_three_signed_conjugation {G : Type*} [Group G]
    (H : Subgroup G) (a b : G) (ha : a * a ∈ H) (hb : b * b ∈ H)
    (hc : ∀ x ∈ H, a * x * a⁻¹ ∈ H ∧ b * x * b⁻¹ ∈ H)
    (side negative : Bool) (x : G) (hx : x ∈ H) :
    (if negative then (if side then b else a)⁻¹ else (if side then b else a)) * x *
      (if negative then (if side then b else a)⁻¹ else (if side then b else a))⁻¹ ∈ H := by
  cases side <;> cases negative <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, inv_inv]
  · exact (hc x hx).1
  · exact peripheral_inverse_conjugation_of_square_mem H a ha (fun x hx => (hc x hx).1) x hx
  · exact (hc x hx).2
  · exact peripheral_inverse_conjugation_of_square_mem H b hb (fun x hx => (hc x hx).2) x hx

end HodgeLean.Foundations.Program.G34Native
