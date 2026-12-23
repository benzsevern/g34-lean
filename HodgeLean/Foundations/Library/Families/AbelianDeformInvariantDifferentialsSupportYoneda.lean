module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Bijectivity of a Kähler lift by the module Yoneda argument

Support for the affine trivialization of Kähler differentials. For a
`k`-derivation `E : A → A ⊗ ω`, the `A`-linear map `Ω[A⁄k] → A ⊗ ω` it induces
is bijective as soon as the universal derivation factors through `E` and the
factorization of the zero derivation through `E` is unique. A factorization
of a derivation `A → N` is a `k`-linear map `ω → N`, extended `A`-linearly.
-/

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportYoneda

universe u

variable {k A ω : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup ω] [Module k ω]

/-- The Kähler lift of `E : A → A ⊗ ω` is bijective when the universal
derivation factors through `E` and only the zero map factors the zero
derivation through `E`. -/
private theorem liftKaehlerDifferential_bijective (E : Derivation k A (A ⊗[k] ω))
    (hex : ∃ ψ : ω →ₗ[k] Ω[A⁄k], (ψ.liftBaseChange A).compDer E = KaehlerDifferential.D k A)
    (huniq : ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      (ψ : ω →ₗ[k] N), (ψ.liftBaseChange A).compDer E = 0 → ψ = 0) :
    Function.Bijective E.liftKaehlerDifferential := by
  constructor
  · obtain ⟨ψ, hψ⟩ := hex
    have hinv : ψ.liftBaseChange A ∘ₗ E.liftKaehlerDifferential = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      change ψ.liftBaseChange A (E.liftKaehlerDifferential (KaehlerDifferential.D k A a)) =
        KaehlerDifferential.D k A a
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact DFunLike.congr_fun hψ a
    exact Function.LeftInverse.injective (g := ψ.liftBaseChange A)
      fun x => LinearMap.congr_fun hinv x
  · let P := LinearMap.range E.liftKaehlerDifferential
    let q := P.mkQ
    let ψ : ω →ₗ[k] (A ⊗[k] ω) ⧸ P := q.restrictScalars k ∘ₗ TensorProduct.mk k A ω 1
    have hq : ψ.liftBaseChange A = q := by
      refine TensorProduct.AlgebraTensorModule.ext fun a c => ?_
      rw [LinearMap.liftBaseChange_tmul]
      change a • q (1 ⊗ₜ c) = q (a ⊗ₜ c)
      rw [← q.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hzero : (ψ.liftBaseChange A).compDer E = 0 := by
      ext a
      rw [hq]
      change q (E a) = 0
      exact (Submodule.Quotient.mk_eq_zero P).2
        ⟨KaehlerDifferential.D k A a, E.liftKaehlerDifferential_comp_D a⟩
    have hψ0 := huniq _ ψ hzero
    intro x
    have hx : q x = 0 := by
      rw [← hq, hψ0]
      simp
    exact LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero P).1 hx)

#print axioms liftKaehlerDifferential_bijective

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportYoneda
