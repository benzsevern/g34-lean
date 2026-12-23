module

public import Mathlib.Data.Fintype.Fin
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPermutation

@[expose] public section

/-! # Six retained permutation states for the local three-strand calculation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The six permutation sections, with their positive word order retained. -/
inductive PeripheralThreeState
  | identity | left | right | leftRight | rightLeft | half
  deriving DecidableEq

/-- Left multiplication by the selected adjacent swap; a negative letter has
exactly the same permutation transition as a positive letter. -/
def PeripheralThreeState.step (side : Bool) : PeripheralThreeState → PeripheralThreeState :=
  match side with
  | false => fun q => match q with
    | .identity => .left
    | .left => .identity
    | .right => .leftRight
    | .leftRight => .right
    | .rightLeft => .half
    | .half => .rightLeft
  | true => fun q => match q with
    | .identity => .right
    | .left => .rightLeft
    | .right => .identity
    | .leftRight => .half
    | .rightLeft => .left
    | .half => .leftRight

/-- The actual positive section word evaluated in any group. -/
def PeripheralThreeState.value {G : Type*} [Group G] (a b : G) : PeripheralThreeState → G
  | .identity => 1
  | .left => a
  | .right => b
  | .leftRight => a * b
  | .rightLeft => b * a
  | .half => a * b * a

/-- Retain the actual permutation of each section. -/
def PeripheralThreeState.permutation (q : PeripheralThreeState) : Equiv.Perm (Fin 3) :=
  q.value (Equiv.swap 0 1) (Equiv.swap 1 2)

/-- Every section transition retains its exact adjacent swap. -/
theorem peripheral_three_state_permutation_step (side : Bool) (q : PeripheralThreeState) :
    (q.step side).permutation =
      (if side then Equiv.swap 1 2 else Equiv.swap 0 1) * q.permutation := by
  cases side <;> cases q <;> decide

/-- The six section labels have six distinct actual permutations. -/
theorem peripheral_three_state_permutation_injective :
    Function.Injective PeripheralThreeState.permutation := by
  intro q r
  cases q <;> cases r <;> decide

/-- Evaluate the retained permutation state of a signed word. -/
def peripheralThreeWordState : List (Bool × Bool) → PeripheralThreeState
  | [] => .identity
  | p :: w => (peripheralThreeWordState w).step p.1

/-- Evaluate the same signed word in a group with two specified generators. -/
def peripheralThreeWordValue {G : Type*} [Group G] (a b : G) : List (Bool × Bool) → G
  | [] => 1
  | p :: w =>
      (if p.2 then (if p.1 then b else a)⁻¹ else (if p.1 then b else a)) *
        peripheralThreeWordValue a b w

end HodgeLean.Foundations.Program.G34Native
