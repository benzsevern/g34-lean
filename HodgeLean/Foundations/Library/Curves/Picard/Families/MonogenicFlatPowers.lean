module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.MonogenicPowers
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

/-! # Canonical powers in finite flat monogenic algebras of constant rank
-/

noncomputable section
open Polynomial TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem monogenic_flat_powers_bijective {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Flat R A]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤) (n : ℕ)
    (hn : ∀ (m : Ideal R) [m.IsMaximal], Module.rankAtStalk A ⟨m, inferInstance⟩ = n) :
    Function.Bijective (Finsupp.linearCombination R (fun i : Fin n => a ^ (i : ℕ))) := by
  letI : ∀ (m : Ideal R) [m.IsMaximal], Module R (Localization.AtPrime m) :=
    fun m _ => @Algebra.toModule R (Localization.AtPrime m) _ _ inferInstance
  apply bijective_of_isLocalized_maximal
    (fun (m : Ideal R) _ => Fin n →₀ Localization.AtPrime m)
    (fun (m : Ideal R) _ => Finsupp.mapRange.linearMap (Algebra.linearMap R (Localization.AtPrime m)))
    (fun (m : Ideal R) _ => Localization.AtPrime m ⊗[R] A)
    (fun (m : Ideal R) _ => TensorProduct.mk R (Localization.AtPrime m) A 1)
  intro m hm
  haveI : Module.Free (Localization.AtPrime m) ((Localization.AtPrime m) ⊗[R] A) := Module.free_of_flat_of_isLocalRing
  have hgen : Algebra.adjoin (Localization.AtPrime m) ({1 ⊗ₜ[R] a} : Set ((Localization.AtPrime m) ⊗[R] A)) = ⊤ := by
    simpa only [Set.image_singleton] using
      (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (R := R) (A := (Localization.AtPrime m)) ({a} : Set A) ha)
  have hdim : Module.finrank (Localization.AtPrime m) ((Localization.AtPrime m) ⊗[R] A) = n :=
    (Module.rankAtStalk_eq_finrank_tensorProduct (R := R) (M := A)
      ⟨m, inferInstance⟩).symm.trans (hn m)
  rw [IsLocalizedModule.map_linearCombination]
  have hbij := monogenic_free_powers_bijective ((1 : Localization.AtPrime m) ⊗ₜ[R] a) hgen n hdim
  convert hbij using 1
  ext x
  simp only [LinearMap.restrictScalars_apply, Finsupp.linearCombination_apply,
    Function.comp_apply, TensorProduct.mk_apply, Algebra.TensorProduct.tmul_pow, one_pow]

end HodgeLean.Foundations.Curves.Picard.Families
