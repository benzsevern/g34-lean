module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.Basic
public import HodgeLean.Foundations.Library.Algebra.SignedCopies
public import Mathlib.Data.Nat.Totient

@[expose] public section

noncomputable section

open HodgeLean.Adapters HodgeLean.Foundations
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

theorem signedCopies_ordered_complements_aux
    {I B : Type*} (t : Finset B) (a : B → ℤ)
    (J : I → AbelianQuotient.Variety)
    (S : ∀ s, t → AbelianQuotient.Subvariety (J s)) :
    ∃ (r : ℕ) (e : Fin r ≃ SignedCopies t a)
      (N : ∀ s, SignedCopies t a → AbelianQuotient.Subvariety (J s)),
      ∀ s k, ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S s k.1) (N s k)) := by
  classical
  refine ⟨Fintype.card (SignedCopies t a), (Fintype.equivFin (SignedCopies t a)).symm,
    fun s k => Classical.choose (AbelianQuotient.complement_exists (S s k.1)), ?_⟩
  intro s k
  exact Classical.choose_spec (AbelianQuotient.complement_exists (S s k.1))

theorem ordered_occurrence_degrees_of_totient_aux
    {I B : Type*} {t : Finset B} {a : B → ℤ} {r : ℕ}
    (e : Fin r ≃ SignedCopies t a)
    (Q : I → Fin r → AbelianQuotient.Variety)
    (order : t → ℕ) (h : I → t → ℕ)
    (hdim : ∀ s j, 2 * TopologicalSpace.dim (Q s j).X.left =
      (order (e j).1).totient * h s (e j).1)
    (he : ∀ s b, h s b % 2 = 0) :
    ∃ m : I → Fin r → ℕ,
      (∀ s j, m s j = ((order (e j).1).totient - 1) * h s (e j).1) ∧
      (∀ s j, m s j ≤ 2 * TopologicalSpace.dim (Q s j).X.left) ∧
      (∀ s, (∑ j, m s j) % 2 = 0) := by
  refine ⟨fun s j => ((order (e j).1).totient - 1) * h s (e j).1,
    fun _ _ => rfl, ?_, ?_⟩
  · intro s j
    rw [hdim s j]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · intro s
    apply Nat.mod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (he s (e j).1)) _

#print axioms signedCopies_ordered_complements_aux
#print axioms ordered_occurrence_degrees_of_totient_aux

end HodgeLean.Foundations.Program.G34Native
