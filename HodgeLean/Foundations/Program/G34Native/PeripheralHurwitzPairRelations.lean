module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquareQuotient
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzRelations

@[expose] public section

/-! # Literal braid relations in the retained pair group -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The positive adjacent letter at a retained natural index. -/
def peripheralHurwitzPositiveLetter {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    PeripheralHurwitzLetter n :=
  ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, rfl, false⟩

/-- The braid relation retains both the actual substitution and its literal permutation. -/
theorem peripheral_hurwitz_pair_braid {n : ℕ} (i : ℕ) (hi : i + 2 < n) :
    peripheralHurwitzPair (peripheralHurwitzPositiveLetter (i + 1) (by omega : i + 1 + 1 < n)) *
      peripheralHurwitzPair (peripheralHurwitzPositiveLetter i (by omega : i + 1 < n)) *
      peripheralHurwitzPair (peripheralHurwitzPositiveLetter (i + 1) (by omega : i + 1 + 1 < n)) =
    peripheralHurwitzPair (peripheralHurwitzPositiveLetter i (by omega : i + 1 < n)) *
      peripheralHurwitzPair (peripheralHurwitzPositiveLetter (i + 1) (by omega : i + 1 + 1 < n)) *
      peripheralHurwitzPair (peripheralHurwitzPositiveLetter i (by omega : i + 1 < n)) := by
  apply Prod.ext
  · apply MulEquiv.toMonoidHom_injective
    exact (peripheral_hurwitz_braid_relation
      (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩
      (by intro h; have hh := congrArg Fin.val h; change i = i + 1 at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; change i = i + 2 at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; change i + 1 = i + 2 at hh; omega)).symm
  · change Equiv.swap (i + 1) (i + 1 + 1) * Equiv.swap i (i + 1) *
        Equiv.swap (i + 1) (i + 1 + 1) =
      Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 1 + 1) * Equiv.swap i (i + 1)
    apply Equiv.ext
    intro j
    by_cases h0 : j = i
    · subst j
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        show i ≠ i + 1 by omega, show i ≠ i + 1 + 1 by omega,
        show i + 1 + 1 ≠ i by omega, show i + 1 + 1 ≠ i + 1 by omega]
    · by_cases h1 : j = i + 1
      · subst j
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        show i ≠ i + 1 by omega, show i ≠ i + 1 + 1 by omega,
        show i + 1 + 1 ≠ i by omega, show i + 1 + 1 ≠ i + 1 by omega]
      · by_cases h2 : j = i + 1 + 1
        · subst j
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        show i ≠ i + 1 by omega, show i ≠ i + 1 + 1 by omega,
        show i + 1 + 1 ≠ i by omega, show i + 1 + 1 ≠ i + 1 by omega]
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]

/-- Distant positive adjacent pairs commute in both retained coordinates. -/
theorem peripheral_hurwitz_pair_distant {n : ℕ} (i j : ℕ)
    (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j) :
    Commute (peripheralHurwitzPair (peripheralHurwitzPositiveLetter i hi))
      (peripheralHurwitzPair (peripheralHurwitzPositiveLetter j hj)) := by
  apply Prod.ext
  · apply MulEquiv.toMonoidHom_injective
    exact peripheral_hurwitz_disjoint_relation
      (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ ⟨j, by omega⟩ ⟨j + 1, hj⟩
      (by intro h; have hh := congrArg Fin.val h; change i = j at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; change i = j + 1 at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; change i + 1 = j at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; change i + 1 = j + 1 at hh; omega)
  · change Commute (Equiv.swap i (i + 1)) (Equiv.swap j (j + 1))
    apply Equiv.ext
    intro k
    by_cases h0 : k = i
    · subst k
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, show i ≠ j by omega,
        show i ≠ j + 1 by omega, show i + 1 ≠ j by omega, show i + 1 ≠ j + 1 by omega]
    · by_cases h1 : k = i + 1
      · subst k
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, show i ≠ j by omega,
          show i ≠ j + 1 by omega, show i + 1 ≠ j by omega, show i + 1 ≠ j + 1 by omega]
      · by_cases h2 : k = j
        · subst k
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, show j ≠ i by omega,
            show j + 1 ≠ i by omega, show j ≠ i + 1 by omega, show j + 1 ≠ i + 1 by omega]
        · by_cases h3 : k = j + 1
          · subst k
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, show j ≠ i by omega,
              show j + 1 ≠ i by omega, show j ≠ i + 1 by omega, show j + 1 ≠ i + 1 by omega]
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h3]

end HodgeLean.Foundations.Program.G34Native
