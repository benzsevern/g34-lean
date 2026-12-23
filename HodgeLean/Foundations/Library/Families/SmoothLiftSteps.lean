module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

/-! # S1-C1ab steps: reduction modulo a square-zero ideal

Helper lemmas for unit S1-C1ab (= W4-C1a/C1b) of the S1 C-chain. For a ring `T'`, an ideal
`I` with `I ^ 2 = ⊥` and a `T'`-algebra `C`, the reduction `x ↦ 1 ⊗ₜ x : C → (T' ⧸ I) ⊗[T'] C` is onto, has kernel
inside `I C := I.map (algebraMap T' C)`, a square-zero ideal; and an algebra endomorphism of `C` that reduces to the
identity fixes `I C` pointwise and is bijective. For a `T'`-module `M` whose reduction `(T' ⧸ I) ⊗[T'] M` is flat
over `T' ⧸ I`, tensoring with `M` keeps injective maps between `T'`-modules killed by `I` injective.
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.SmoothLiftSteps

variable {T' : Type} [CommRing T'] (I : Ideal T')

/-- Two elements of `C` have the same reduction in `(T' ⧸ I) ⊗[T'] C` exactly when they agree modulo `I C`. -/
theorem one_tmul_eq_one_tmul_iff (C : Type) [CommRing C] [Algebra T' C] (x y : C) :
    (1 : T' ⧸ I) ⊗ₜ[T'] x = 1 ⊗ₜ y ↔ x - y ∈ I.map (algebraMap T' C) := by
  rw [← Ideal.Quotient.eq]
  constructor
  · intro h
    apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).injective
    exact h
  · intro h
    exact congrArg (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I) h

/-- The kernel of the reduction map `C → (T' ⧸ I) ⊗[T'] C` lies in `I C`. -/
theorem ker_includeRight_le (C : Type) [CommRing C] [Algebra T' C] :
    RingHom.ker ((Algebra.TensorProduct.includeRight : C →ₐ[T'] (T' ⧸ I) ⊗[T'] C) :
      C →+* (T' ⧸ I) ⊗[T'] C) ≤ I.map (algebraMap T' C) := by
  intro x hx
  have hx' : (1 : T' ⧸ I) ⊗ₜ[T'] x = 1 ⊗ₜ (0 : C) := by
    have h0 := RingHom.mem_ker.mp hx
    simp only [TensorProduct.tmul_zero]
    exact h0
  simpa using (one_tmul_eq_one_tmul_iff I C x 0).mp hx'

/-- `I C` is square zero when `I` is. -/
theorem map_sq_eq_bot (hI : I ^ 2 = ⊥) (C : Type) [CommRing C] [Algebra T' C] :
    I.map (algebraMap T' C) ^ 2 = ⊥ := by
  rw [← Ideal.map_pow, hI, Ideal.map_bot]

/-- The reduction map `C → (T' ⧸ I) ⊗[T'] C` is onto. -/
theorem includeRight_surjective (C : Type) [CommRing C] [Algebra T' C] :
    Function.Surjective (Algebra.TensorProduct.includeRight : C →ₐ[T'] (T' ⧸ I) ⊗[T'] C) :=
  Algebra.TensorProduct.includeRight_surjective C Ideal.Quotient.mk_surjective

/-- The reduction map `C → (T' ⧸ I) ⊗[T'] C` has a nilpotent kernel when `I ^ 2 = ⊥`. -/
theorem isNilpotent_ker_includeRight (hI : I ^ 2 = ⊥) (C : Type) [CommRing C] [Algebra T' C] :
    IsNilpotent (RingHom.ker ((Algebra.TensorProduct.includeRight : C →ₐ[T'] (T' ⧸ I) ⊗[T'] C) :
      C →+* (T' ⧸ I) ⊗[T'] C)) :=
  ⟨2, le_bot_iff.mp ((Ideal.pow_right_mono (ker_includeRight_le I C) 2).trans
    (map_sq_eq_bot I hI C).le)⟩

/-- An algebra endomorphism of `C` that is the identity modulo the square-zero ideal `I C` fixes `I C`
pointwise. -/
theorem fixes_map_of_sub_mem (hI : I ^ 2 = ⊥) {C : Type} [CommRing C] [Algebra T' C]
    (g : C →ₐ[T'] C) (hg : ∀ x, g x - x ∈ I.map (algebraMap T' C)) :
    ∀ y ∈ I.map (algebraMap T' C), g y = y := by
  intro y hy
  replace hy : y ∈ Submodule.span C ((algebraMap T' C) '' (I : Set T')) := hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, -, rfl⟩ := hz
    exact g.commutes i
  | zero => exact map_zero g
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a ha' ha =>
    rw [smul_eq_mul, map_mul, ha]
    have hmem : (g c - c) * a ∈ I.map (algebraMap T' C) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hg c) ha'
    rw [map_sq_eq_bot I hI C, Ideal.mem_bot, sub_mul, sub_eq_zero] at hmem
    exact hmem

/-- An algebra endomorphism of `C` that is the identity modulo the square-zero ideal `I C` is bijective
(its inverse is `y ↦ y - (g y - y)`). -/
theorem bijective_of_sub_mem (hI : I ^ 2 = ⊥) {C : Type} [CommRing C] [Algebra T' C]
    (g : C →ₐ[T'] C) (hg : ∀ x, g x - x ∈ I.map (algebraMap T' C)) :
    Function.Bijective g := by
  have hfix := fixes_map_of_sub_mem I hI g hg
  refine ⟨fun a b hab => ?_, fun y => ⟨y - (g y - y), ?_⟩⟩
  · have hmem : a - b ∈ I.map (algebraMap T' C) := by
      have h := hg (a - b)
      rwa [map_sub, hab, sub_self, zero_sub, neg_mem_iff] at h
    have h := hfix _ hmem
    rw [map_sub, hab, sub_self] at h
    exact sub_eq_zero.mp h.symm
  · rw [map_sub, hfix _ (hg y)]
    exact sub_sub_cancel _ _

/-- For a `T'`-module `M` whose reduction `(T' ⧸ I) ⊗[T'] M` is flat over `T' ⧸ I`, tensoring with `M` keeps an
injective map between `T'`-modules killed by `I` injective: through `X ⊗[T'] M ≃ X ⊗[T' ⧸ I] ((T' ⧸ I) ⊗[T'] M)`
(Mathlib `TensorProduct.AlgebraTensorModule.cancelBaseChange`). -/
theorem rTensor_injective_of_isTorsionBySet (M : Type) [AddCommGroup M] [Module T' M]
    [Module.Flat (T' ⧸ I) ((T' ⧸ I) ⊗[T'] M)]
    {X Y : Type} [AddCommGroup X] [Module T' X] [AddCommGroup Y] [Module T' Y]
    (hX : Module.IsTorsionBySet T' X I) (hY : Module.IsTorsionBySet T' Y I)
    (f : X →ₗ[T'] Y) (hf : Function.Injective f) : Function.Injective (f.rTensor M) := by
  let : Module (T' ⧸ I) X := hX.module
  let : Module (T' ⧸ I) Y := hY.module
  have : IsScalarTower T' (T' ⧸ I) X := hX.isScalarTower
  have : IsScalarTower T' (T' ⧸ I) Y := hY.isScalarTower
  let f' : X →ₗ[T' ⧸ I] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact map_smul f r x }
  have h1 : Function.Injective (f'.rTensor ((T' ⧸ I) ⊗[T'] M)) :=
    Module.Flat.rTensor_preserves_injective_linearMap f' hf
  let eX := TensorProduct.AlgebraTensorModule.cancelBaseChange T' (T' ⧸ I) (T' ⧸ I) X M
  let eY := TensorProduct.AlgebraTensorModule.cancelBaseChange T' (T' ⧸ I) (T' ⧸ I) Y M
  have hsq : ∀ z, eY (f'.rTensor ((T' ⧸ I) ⊗[T'] M) z) = f.rTensor M (eX z) := by
    intro z
    induction z with
    | tmul x w =>
      induction w with
      | tmul a m =>
        simp only [eX, eY, LinearMap.rTensor_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        exact congrArg (· ⊗ₜ[T'] m) (map_smul f' a x).symm
      | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  intro u v huv
  apply eX.symm.injective
  apply h1
  apply eY.injective
  rw [hsq, hsq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact huv

end HodgeLean.Foundations.Library.Families.SmoothLiftSteps

end
