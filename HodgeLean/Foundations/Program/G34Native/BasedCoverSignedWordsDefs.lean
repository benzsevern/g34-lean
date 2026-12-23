module
-- shake: keep-all

public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native.BasedCoverSignedWords

/-- Evaluate a word in its listed multiplication order. A true sign denotes inversion.
Source: The ordered product in the universal property of a group presentation. -/
def eval {ι G : Type*} [Group G] (labels : ι → G) (word : List (ι × Bool)) : G :=
  (word.map fun letter ↦ if letter.2 then (labels letter.1)⁻¹ else labels letter.1).prod

example {G : Type*} [Group G] (g : G) : eval (fun _ : Unit ↦ g) [((), true)] = g⁻¹ := by
  simp [eval]

end HodgeLean.Foundations.Program.G34Native.BasedCoverSignedWords
