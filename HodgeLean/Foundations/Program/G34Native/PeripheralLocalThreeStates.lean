module

public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeStates

@[expose] public section

/-! # The six permutation sections on three retained indices in an arbitrary rank -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every state transition retains the actual swaps on the three chosen indices. -/
theorem peripheral_local_three_state_step {α : Type*} [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (side : Bool) (q : PeripheralThreeState) :
    (q.step side).value (Equiv.swap a b) (Equiv.swap b c) =
      (if side then Equiv.swap b c else Equiv.swap a b) *
        q.value (Equiv.swap a b) (Equiv.swap b c) := by
  apply Equiv.ext
  intro j
  by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hjc : j = c <;>
    cases side <;> cases q <;>
    simp_all [PeripheralThreeState.step, PeripheralThreeState.value, Equiv.swap_apply_def,
      hab.symm, hac.symm, hbc.symm]

/-- Identity of the actual permutation forces the identity section, even in a
larger ambient index type. -/
theorem peripheral_local_three_state_identity {α : Type*} [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (q : PeripheralThreeState)
    (h : q.value (Equiv.swap a b) (Equiv.swap b c) = 1) :
    q = PeripheralThreeState.identity := by
  cases q with
  | identity => rfl
  | left =>
      have hx := congrArg (fun p : Equiv.Perm α => p a) h
      simp [PeripheralThreeState.value, Equiv.swap_apply_def, hab, hab.symm] at hx
  | right =>
      have hx := congrArg (fun p : Equiv.Perm α => p b) h
      simp [PeripheralThreeState.value, Equiv.swap_apply_def, hbc, hbc.symm] at hx
  | leftRight =>
      have hx := congrArg (fun p : Equiv.Perm α => p c) h
      simp [PeripheralThreeState.value, Equiv.swap_apply_def, hab, hab.symm,
        hac, hac.symm, hbc, hbc.symm] at hx
  | rightLeft =>
      have hx := congrArg (fun p : Equiv.Perm α => p a) h
      simp [PeripheralThreeState.value, Equiv.swap_apply_def, hab, hab.symm,
        hac, hac.symm, hbc, hbc.symm] at hx
  | half =>
      have hx := congrArg (fun p : Equiv.Perm α => p a) h
      simp [PeripheralThreeState.value, Equiv.swap_apply_def, hab, hab.symm,
        hac, hac.symm, hbc, hbc.symm] at hx

end HodgeLean.Foundations.Program.G34Native
