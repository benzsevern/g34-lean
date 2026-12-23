module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! # Tensor coordinates for derivations at the identity

The augmentation gives the action of the unit chart on derivation values.
The resulting tensor coordinates are normalized by evaluation on sections.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized

universe u

/-- Tensor coordinates for derivations into a base algebra tensored with an
ideal of coefficients, with the chart ring acting through its augmentation.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure AugmentationDerivationCoordinates {k B I : Type u} [Field k]
    [CommRing B] [Algebra k B] [AddCommGroup I] [Module k I] (ε : B →ₐ[k] k) where
  coefficients : ModuleCat.{u} k
  evaluate : B → (coefficients →ₗ[k] I)
  equiv (A : Type u) [CommRing A] [Algebra k A] :
    letI : Module B (A ⊗[k] I) :=
      Module.compHom (A ⊗[k] I) ((Algebra.ofId k A).comp ε).toRingHom
    (A ⊗[k] coefficients) ≃+ Derivation k B (A ⊗[k] I)
  equiv_tmul (A : Type u) [CommRing A] [Algebra k A] (a : A) (v : coefficients) (x : B) :
    equiv A (a ⊗ₜ[k] v) x = a ⊗ₜ[k] evaluate x v

#print axioms AugmentationDerivationCoordinates

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
