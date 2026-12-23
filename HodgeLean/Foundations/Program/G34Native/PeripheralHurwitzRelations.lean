module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzAction

@[expose] public section

/-! # Literal braid relations for the retained Hurwitz substitutions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The three-index braid relation retains the whole free-group substitution.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), equations (14)–(15). -/
theorem peripheral_hurwitz_braid_relation {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (peripheralHurwitzHom a b).comp
        ((peripheralHurwitzHom b c).comp (peripheralHurwitzHom a b)) =
      (peripheralHurwitzHom b c).comp
        ((peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c)) := by
  apply FreeGroup.ext_hom
  intro j
  by_cases hja : j = a
  · subst j
    simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
      hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ite_true, ite_false, map_mul, map_inv] <;> group
  · by_cases hjb : j = b
    · subst j
      simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
        hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ite_true, ite_false, map_mul, map_inv] <;> group
    · by_cases hjc : j = c
      · subst j
        simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
          hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ite_true, ite_false, map_mul, map_inv] <;> group
      · simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
          hja, hjb, hjc, ite_false]

/-- Disjoint index pairs commute as literal substitutions on the entire free group.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), equations (14)–(15). -/
theorem peripheral_hurwitz_disjoint_relation {n : ℕ} (a b c d : Fin n)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (peripheralHurwitzHom a b).comp (peripheralHurwitzHom c d) =
      (peripheralHurwitzHom c d).comp (peripheralHurwitzHom a b) := by
  apply FreeGroup.ext_hom
  intro j
  by_cases hja : j = a
  · subst j
    simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
      hac, had, hbc, hbd, ite_true, ite_false]
  · by_cases hjb : j = b
    · subst j
      simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
        hac, had, hbc, hbd, hja, ite_true, ite_false, map_mul, map_inv]
    · by_cases hjc : j = c
      · subst j
        simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
          hac.symm, had.symm, hbc.symm, hbd.symm, hja, hjb, ite_true, ite_false]
      · by_cases hjd : j = d
        · subst j
          simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
            hac.symm, had.symm, hbc.symm, hbd.symm, hja, hjb, hjc,
            ite_true, ite_false, map_mul, map_inv]
        · simp only [MonoidHom.comp_apply, peripheralHurwitzHom, FreeGroup.lift_apply_of,
            hja, hjb, hjc, hjd, ite_false]

end HodgeLean.Foundations.Program.G34Native
