module

public import HodgeLean.Foundations.Program.G34Native.PeripheralSamePairHurwitz
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquare
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPermutation
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalWordAppend

@[expose] public section

/-! # Pure Hurwitz words with two free generators -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- With two free generators an adjacent letter has exactly the two retained indices. -/
theorem peripheral_two_hurwitz_indices (s : PeripheralHurwitzLetter 2) :
    s.left = 0 ∧ s.right = 1 := by
  have ha := s.adjacent
  constructor
  · apply Fin.ext
    change s.left.val = 0
    omega
  · apply Fin.ext
    change s.right.val = 1
    omega

/-- Any two signed letters on two free generators form an interval word; opposite
signs cancel, and equal signs retain the corresponding squared twist. -/
theorem peripheral_two_hurwitz_pair (s t : PeripheralHurwitzLetter 2) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple 2)),
      (∀ q ∈ v, q.right < Fin.last 2) ∧
      ∀ x, peripheralHurwitzWord [s, t] x = peripheralActionWord v x := by
  obtain ⟨hsl, hsr⟩ := peripheral_two_hurwitz_indices s
  obtain ⟨htl, htr⟩ := peripheral_two_hurwitz_indices t
  exact peripheral_same_pair_hurwitz s t (htl.trans hsl.symm) (htr.trans hsr.symm)

/-- Two letters on two generators cancel their peripheral permutations regardless
of their signs. -/
theorem peripheral_two_hurwitz_pair_permutation (s t : PeripheralHurwitzLetter 2)
    (w : List (PeripheralHurwitzLetter 2)) :
    peripheralHurwitzPermutation (s :: t :: w) = peripheralHurwitzPermutation w := by
  obtain ⟨hsl, hsr⟩ := peripheral_two_hurwitz_indices s
  obtain ⟨htl, htr⟩ := peripheral_two_hurwitz_indices t
  exact peripheral_same_pair_hurwitz_permutation s t
    (htl.trans hsl.symm) (htr.trans hsr.symm) w

/-- Every pure Hurwitz word on two free generators is an interval word, with
all intervals avoiding the final sphere puncture. -/
theorem peripheral_two_hurwitz_intervals (w : List (PeripheralHurwitzLetter 2))
    (hp : peripheralHurwitzPermutation w = Equiv.refl _) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple 2)),
      (∀ q ∈ v, q.right < Fin.last 2) ∧
      ∀ x, peripheralHurwitzWord w x = peripheralActionWord v x := by
  let p : PeripheralHurwitzLetter 2 := ⟨0, 1, rfl, false⟩
  exact peripheral_same_pair_hurwitz_intervals p w
    (fun t _ => peripheral_two_hurwitz_indices t) hp

end HodgeLean.Foundations.Program.G34Native
