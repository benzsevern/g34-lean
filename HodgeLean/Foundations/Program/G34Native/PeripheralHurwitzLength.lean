module

public import HodgeLean.Foundations.Program.G34Native.PeripheralMinimalConjugators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-! # Reduced image length and shortest peripheral conjugators -/

set_option maxHeartbeats 400000
noncomputable section
open scoped BigOperators
namespace HodgeLean.Foundations.Program.G34Native

/-- Sum the reduced lengths of all free-generator images.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115. -/
def peripheralHurwitzLength {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n)) : ℕ :=
  ∑ j : Fin n, FreeGroup.norm (f (FreeGroup.of j))

/-- Total image length counts the retained positive middle letters and twice
the total length of the shortest conjugators. -/
theorem peripheral_hurwitz_length_normal_form {n : ℕ}
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : ∀ j, IsConj (FreeGroup.of (σ j)) (β (FreeGroup.of j))) :
    ∃ c : Fin n → FreeGroup (Fin n),
      (∀ j, c j * FreeGroup.of (σ j) * (c j)⁻¹ = β (FreeGroup.of j)) ∧
      (∀ j b, (c j).toWord.getLast? ≠ some (σ j, b)) ∧
      peripheralHurwitzLength β.toMonoidHom =
        2 * (∑ j : Fin n, FreeGroup.norm (c j)) + n := by
  obtain ⟨c, hc, hlast, hnorm⟩ :=
    peripheral_free_conjugator_normal_form (fun j => β (FreeGroup.of j)) σ h
  refine ⟨c, hc, hlast, ?_⟩
  unfold peripheralHurwitzLength
  simp only [MulEquiv.coe_toMonoidHom, hnorm, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  simp

end HodgeLean.Foundations.Program.G34Native
