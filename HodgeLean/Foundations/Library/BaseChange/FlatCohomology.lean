module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.FlatCohomologyProofs

@[expose] public section

/-! # Flat scalar extension of positive cohomology

This statement compares the literal module quotients at a composable pair
of differentials. The geometric transport uses the ordered affine Čech model.
The comparison stops at flat scalar extension of module cohomology.

 -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
universe uR uA u₀ u₁ u₂

/-- Implication from flatness of the scalar algebra: taking cohomology at
the middle term commutes with scalar extension.
Source: Stacks Project, Lemma 30.5.2 (Tag 02KH), exactness step of the Čech argument. -/
theorem cohomology_flat_baseChange_equiv
    {R : Type uR} {A : Type uA} {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
    [Module R C₀] [Module R C₁] [Module R C₂] [Module.Flat R A]
    (d : C₀ →ₗ[R] C₁) (e : C₁ →ₗ[R] C₂) (hd : e.comp d = 0) :
    Nonempty
      ((A ⊗[R] (LinearMap.ker e ⧸
          (LinearMap.range d).comap (LinearMap.ker e).subtype)) ≃ₗ[A]
        (LinearMap.ker (e.baseChange A) ⧸
          (LinearMap.range (d.baseChange A)).comap (LinearMap.ker (e.baseChange A)).subtype)) :=
  cohomology_flat_baseChange_equiv_aux d e hd

example {R : Type uR} {A : Type uA} {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
    [Module R C₀] [Module R C₁] [Module R C₂] [Module.Flat R A]
    (d : C₀ →ₗ[R] C₁) (e : C₁ →ₗ[R] C₂) (hd : e.comp d = 0) :
    Nonempty
      ((A ⊗[R] (LinearMap.ker e ⧸
          (LinearMap.range d).comap (LinearMap.ker e).subtype)) ≃ₗ[A]
        (LinearMap.ker (e.baseChange A) ⧸
          (LinearMap.range (d.baseChange A)).comap (LinearMap.ker (e.baseChange A)).subtype)) :=
  cohomology_flat_baseChange_equiv d e hd

end HodgeLean.Foundations.Library.BaseChange
