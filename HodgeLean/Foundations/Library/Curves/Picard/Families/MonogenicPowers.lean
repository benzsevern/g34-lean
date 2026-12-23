module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.MonogenicFreeAlgebra

@[expose] public section

/-! # Bijectivity of the canonical finite list of powers
-/

noncomputable section
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem monogenic_free_powers_bijective {R A : Type*} [CommRing R] [Nontrivial R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤) (n : ℕ)
    (hn : Module.finrank R A = n) :
    Function.Bijective (Finsupp.linearCombination R (fun i : Fin n => a ^ (i : ℕ))) := by
  obtain ⟨b, hb, hdim⟩ := monogenic_free_powerBasis a ha
  let B := b.basis.reindex (finCongr (hdim.trans hn))
  have hB : (fun i : Fin n => a ^ (i : ℕ)) = B := by
    funext i
    simp only [B, Module.Basis.reindex_apply, b.basis_eq_pow, hb]
    rfl
  rw [hB, ← B.coe_repr_symm]
  exact B.repr.symm.bijective

end HodgeLean.Foundations.Curves.Picard.Families
