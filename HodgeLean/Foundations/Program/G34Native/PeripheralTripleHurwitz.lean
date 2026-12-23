module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzAction

@[expose] public section

/-! # The full three-strand Hurwitz twist with all indices retained -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The cube of the adjacent two-letter cycle conjugates precisely its three
retained generators by the reversed three-letter boundary.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, full twists. -/
theorem peripheral_hurwitz_triple_cube_generators {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : Fin n) :
    let H := (peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c)
    H (H (H (FreeGroup.of k))) =
      if k = a ∨ k = b ∨ k = c then
        (FreeGroup.of c * FreeGroup.of b * FreeGroup.of a) * FreeGroup.of k *
          (FreeGroup.of c * FreeGroup.of b * FreeGroup.of a)⁻¹
      else FreeGroup.of k := by
  dsimp only
  by_cases hka : k = a
  · subst k
    simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
      hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ite_true, ite_false,
      true_or, map_mul, map_inv] <;> group
  · by_cases hkb : k = b
    · subst k
      simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
        hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ite_true, ite_false,
        true_or, or_true, map_mul, map_inv] <;> group
    · by_cases hkc : k = c
      · subst k
        simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
          hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ite_true, ite_false,
          or_true, map_mul, map_inv] <;> group
      · simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
          hka, hkb, hkc, ite_false, false_or]

end HodgeLean.Foundations.Program.G34Native
