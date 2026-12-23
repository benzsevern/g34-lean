module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzLength
public import HodgeLean.Foundations.Program.G34Native.PeripheralPositiveWords
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # The minimum-length case of Artin reduction -/

set_option maxHeartbeats 400000
noncomputable section
open scoped BigOperators
namespace HodgeLean.Foundations.Program.G34Native

/-- At the minimum possible total image length, a boundary-preserving peripheral
substitution is the identity, including its retained permutation.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), p. 114,
base case in the proof of Theorem 16. -/
theorem peripheral_hurwitz_minimum {n : ℕ}
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (hcβ : ∀ j, IsConj (FreeGroup.of (σ j)) (β (FreeGroup.of j)))
    (hfix : β (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod)
    (hmin : peripheralHurwitzLength β.toMonoidHom = n) : β = MulEquiv.refl _ := by
  obtain ⟨c, hc, _, hlen⟩ := peripheral_hurwitz_length_normal_form β σ hcβ
  have hsum : (∑ j : Fin n, FreeGroup.norm (c j)) = 0 := by omega
  have hcz : ∀ j, c j = 1 := by
    intro j
    have hj : FreeGroup.norm (c j) ≤ ∑ k : Fin n, FreeGroup.norm (c k) :=
      Finset.single_le_sum (f := fun k : Fin n => FreeGroup.norm (c k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    apply FreeGroup.norm_eq_zero.mp
    omega
  have hgen : ∀ j, β (FreeGroup.of j) = FreeGroup.of (σ j) := by
    intro j
    rw [← hc j, hcz]
    simp only [one_mul, inv_one, mul_one]
  have hbσ : (List.ofFn (fun j => FreeGroup.of (σ j))).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod := by
    simpa only [map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def, hgen] using hfix
  have hσ := peripheral_free_permutation_boundary σ hbσ
  have heq : β.toMonoidHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    change β (FreeGroup.of j) = FreeGroup.of j
    rw [hgen, hσ]
    rfl
  apply MulEquiv.ext
  intro x
  exact DFunLike.congr_fun heq x

/-- Every nonidentity substitution in Artin reduction lies strictly above the
minimum length, so only the cancellation case remains. -/
theorem peripheral_hurwitz_above_minimum {n : ℕ}
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (hc : ∀ j, IsConj (FreeGroup.of (σ j)) (β (FreeGroup.of j)))
    (hfix : β (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod)
    (hne : β ≠ MulEquiv.refl _) : n < peripheralHurwitzLength β.toMonoidHom := by
  obtain ⟨c, _, _, hlen⟩ := peripheral_hurwitz_length_normal_form β σ hc
  have hneq : peripheralHurwitzLength β.toMonoidHom ≠ n := by
    intro he
    exact hne (peripheral_hurwitz_minimum β σ hc hfix he)
  omega

end HodgeLean.Foundations.Program.G34Native
