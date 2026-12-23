module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

/-! # Adjacent Hurwitz actions in the reversed boundary convention -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The positive Hurwitz substitution sends the left letter to the right letter.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), equations
(14)–(15), in the reversed-product convention. -/
def peripheralHurwitzHom {n : ℕ} (a b : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun k => if k = a then FreeGroup.of b else
    if k = b then FreeGroup.of b * FreeGroup.of a * (FreeGroup.of b)⁻¹
    else FreeGroup.of k)

/-- The inverse substitution retains the same pair of indices. -/
def peripheralHurwitzInvHom {n : ℕ} (a b : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun k => if k = a then
    (FreeGroup.of a)⁻¹ * FreeGroup.of b * FreeGroup.of a else
    if k = b then FreeGroup.of a else FreeGroup.of k)

/-- Both substitutions cancel on the entire free group, retaining composition order. -/
theorem peripheral_hurwitz_inverse {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (peripheralHurwitzHom a b).comp (peripheralHurwitzInvHom a b) = MonoidHom.id _ ∧
    (peripheralHurwitzInvHom a b).comp (peripheralHurwitzHom a b) = MonoidHom.id _ := by
  constructor
  all_goals
    apply FreeGroup.ext_hom
    intro k
    by_cases hka : k = a
    · subst k
      simp only [MonoidHom.comp_apply, peripheralHurwitzHom, peripheralHurwitzInvHom,
        FreeGroup.lift_apply_of, ite_true, ite_false, hab, hab.symm, map_mul, map_inv,
        MonoidHom.id_apply] <;> group
    · by_cases hkb : k = b
      · subst k
        simp only [MonoidHom.comp_apply, peripheralHurwitzHom, peripheralHurwitzInvHom,
          FreeGroup.lift_apply_of, ite_true, ite_false, hab, hab.symm, map_mul, map_inv,
          MonoidHom.id_apply] <;> group
      · simp only [MonoidHom.comp_apply, peripheralHurwitzHom, peripheralHurwitzInvHom,
          FreeGroup.lift_apply_of, hka, hkb, ite_false, MonoidHom.id_apply]

/-- The Hurwitz substitution is an automorphism with its explicit inverse. -/
def peripheralHurwitzEquiv {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    FreeGroup (Fin n) ≃* FreeGroup (Fin n) where
  toFun := peripheralHurwitzHom a b
  invFun := peripheralHurwitzInvHom a b
  left_inv x := DFunLike.congr_fun (peripheral_hurwitz_inverse a b hab).2 x
  right_inv x := DFunLike.congr_fun (peripheral_hurwitz_inverse a b hab).1 x
  map_mul' := (peripheralHurwitzHom a b).map_mul

/-- The substitution permutes the two generator conjugacy classes by the same swap. -/
theorem peripheral_hurwitz_conjugacy {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (k : Fin n) :
    IsConj (FreeGroup.of (Equiv.swap a b k)) (peripheralHurwitzEquiv a b hab (FreeGroup.of k)) := by
  change IsConj _ (peripheralHurwitzHom a b (FreeGroup.of k))
  by_cases hka : k = a
  · subst k
    simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, ite_true, Equiv.swap_apply_left]
    exact IsConj.refl _
  · by_cases hkb : k = b
    · subst k
      simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, hab.symm, ite_false,
        ite_true, Equiv.swap_apply_right]
      exact isConj_iff.mpr ⟨FreeGroup.of b, rfl⟩
    · simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, hka, hkb, ite_false,
        Equiv.swap_apply_of_ne_of_ne hka hkb]
      exact IsConj.refl _

/-- Squaring a Hurwitz substitution conjugates both affected generators by their
reversed pair product, and fixes every other generator. -/
theorem peripheral_hurwitz_square_generators {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (k : Fin n) :
    (peripheralHurwitzHom a b) ((peripheralHurwitzHom a b) (FreeGroup.of k)) =
      if k = a ∨ k = b then
        (FreeGroup.of b * FreeGroup.of a) * FreeGroup.of k *
          (FreeGroup.of b * FreeGroup.of a)⁻¹
      else FreeGroup.of k := by
  by_cases hka : k = a
  · subst k
    simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, ite_true, hab.symm,
      ite_false, true_or, map_mul, map_inv]
    group
  · by_cases hkb : k = b
    · subst k
      simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, ite_true, hab.symm,
        hab, ite_false, or_true, map_mul, map_inv]
      group
    · simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, hka, hkb,
        ite_false, false_or]

end HodgeLean.Foundations.Program.G34Native
