module

import all HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.Ring

/-! # Square-zero coefficients for relative cube descent -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeCubeSquareZeroCoefficients

variable {T R B C : Type u} [CommRing T] [CommRing R] [CommRing B] [CommRing C]
  (π : T →+* R)

private theorem kernel_torsion (hI : RingHom.ker π * RingHom.ker π = ⊥) :
    Module.IsTorsionBySet T (RingHom.ker π) (RingHom.ker π) := by
  intro x a
  apply Subtype.ext
  change a.val * x.val = 0
  have h := Ideal.mul_mem_mul a.property x.property
  rwa [hI, Ideal.mem_bot] at h

private def kernelModule (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) : Module R (RingHom.ker π) :=
  letI := (kernel_torsion π hI).module
  Module.compHom _ (π.quotientKerEquivOfSurjective hπ).symm.toRingHom

private theorem kernelModule_smul (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (t : T) (a : RingHom.ker π) :
    letI := kernelModule π hπ hI
    π t • a = t • a := by
  letI := (kernel_torsion π hI).module
  let e := π.quotientKerEquivOfSurjective hπ
  have ht : e.symm (π t) = Ideal.Quotient.mk (RingHom.ker π) t :=
    e.symm_apply_eq.mpr rfl
  change e.symm (π t) • a = t • a
  rw [ht]
  exact (kernel_torsion π hI).mk_smul t a

variable [Algebra R C]

private def quotientTensorEquiv (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) :
    letI := kernelModule π hπ hI
    letI := ((algebraMap R C).comp π).toAlgebra
    C ⊗[R] RingHom.ker π ≃+ C ⊗[T] RingHom.ker π := by
  letI := kernelModule π hπ hI
  letI := ((algebraMap R C).comp π).toAlgebra
  have hC (t : T) (c : C) : t • c = π t • c := by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  letI : TensorProduct.CompatibleSMul R T C (RingHom.ker π) :=
    ⟨fun t c a => by
      rw [hC t c, ← kernelModule_smul π hπ hI t a, TensorProduct.smul_tmul]⟩
  letI : TensorProduct.CompatibleSMul T R C (RingHom.ker π) :=
    ⟨fun r c a => by
      obtain ⟨t, rfl⟩ := hπ r
      rw [← hC t c, kernelModule_smul π hπ hI t a]
      exact TensorProduct.smul_tmul t c a⟩
  exact (TensorProduct.equivOfCompatibleSMul T R ℕ C (RingHom.ker π)).toAddEquiv

private theorem quotientTensorEquiv_tmul (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (c : C) (a : RingHom.ker π) :
    letI := kernelModule π hπ hI
    letI := ((algebraMap R C).comp π).toAlgebra
    quotientTensorEquiv π hπ hI (c ⊗ₜ[R] a) = c ⊗ₜ[T] a := rfl

variable [Algebra T B]

private theorem reduction_surj_ker_of_isPushout (hπ : Function.Surjective π)
    (q : B →+* C)
    (sq : IsPushout (CommRingCat.ofHom π) (CommRingCat.ofHom (algebraMap T B))
      (CommRingCat.ofHom (algebraMap R C)) (CommRingCat.ofHom q)) :
    Function.Surjective q ∧ RingHom.ker q = (RingHom.ker π).map (algebraMap T B) := by
  letI := π.toAlgebra
  let I := RingHom.ker π
  let J := I.map (algebraMap T B)
  let e₀ : (T ⧸ I) ≃ₐ[T] R := {
    __ := π.quotientKerEquivOfSurjective hπ
    commutes' := fun _ => rfl
  }
  let tensorSquare := CommRingCat.isPushout_tensorProduct T R B
  let e₁ := tensorSquare.isoIsPushout _ _ sq
  let e : (B ⧸ J) ≃+* C :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv.trans
      ((Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : B ≃ₐ[T] B)).toRingEquiv.trans
        e₁.commRingCatIsoToRingEquiv)
  have he (b : B) : e (Ideal.Quotient.mk J b) = q b := by
    change e₁.hom.hom (Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : B ≃ₐ[T] B)
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I (Ideal.Quotient.mk J b))) = q b
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    change e₁.hom.hom (e₀ 1 ⊗ₜ[T] b) = q b
    rw [map_one]
    exact congrArg (fun a : CommRingCat.of B ⟶ CommRingCat.of C => a.hom b)
      (IsPushout.inr_isoIsPushout_hom (CommRingCat.of R) (CommRingCat.of B) tensorSquare sq)
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e.symm c)
    exact ⟨b, by rw [← he, hb, e.apply_symm_apply]⟩
  · ext b
    rw [RingHom.mem_ker, ← he, ← e.map_zero, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem exists_reductionCoefficient (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) [Module.Flat T B]
    (q : B →+* C)
    (sq : IsPushout (CommRingCat.ofHom π) (CommRingCat.ofHom (algebraMap T B))
      (CommRingCat.ofHom (algebraMap R C)) (CommRingCat.ofHom q)) :
    letI := kernelModule π hπ hI
    ∃ coeff : C ⊗[R] RingHom.ker π →+ B,
      (∀ b a, coeff (q b ⊗ₜ[R] a) = b * algebraMap T B a.val) ∧
      Function.Injective coeff ∧ Set.range coeff = (RingHom.ker q : Set B) := by
  letI := kernelModule π hπ hI
  letI := ((algebraMap R C).comp π).toAlgebra
  obtain ⟨hq, hk⟩ := reduction_surj_ker_of_isPushout π hπ q sq
  let q' : B →ₐ[T] C :=
    ⟨q, fun t => congrArg (fun a : CommRingCat.of T ⟶ CommRingCat.of C => a.hom t) sq.w.symm⟩
  obtain ⟨coeff, hm, hi, hr⟩ := AbelianDeformAtlas.exists_idealCoefficient
    (RingHom.ker π) hI q' hq hk
  let e := quotientTensorEquiv (C := C) π hπ hI
  refine ⟨coeff.toAddMonoidHom.comp e.toAddMonoidHom, fun b a => ?_, hi.comp e.injective, ?_⟩
  · change coeff (e (q b ⊗ₜ[R] a)) = _
    rw [quotientTensorEquiv_tmul]
    exact hm b a
  · change Set.range (coeff ∘ e) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ]
    exact hr

private theorem reductionCoefficient_natural
    {B' C' : Type u} [CommRing B'] [CommRing C'] [Algebra T B'] [Algebra R C']
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (q : B →+* C) (hq : Function.Surjective q) (q' : B' →+* C')
    (m : B →ₐ[T] B') (n : C →ₐ[R] C') (hcomm : ∀ b, n (q b) = q' (m b)) :
    letI := kernelModule π hπ hI
    ∀ (coeff : C ⊗[R] RingHom.ker π →+ B) (coeff' : C' ⊗[R] RingHom.ker π →+ B'),
      (∀ b a, coeff (q b ⊗ₜ[R] a) = b * algebraMap T B a.val) →
      (∀ b a, coeff' (q' b ⊗ₜ[R] a) = b * algebraMap T B' a.val) →
      ∀ z, m (coeff z) = coeff' (n.toLinearMap.rTensor (RingHom.ker π) z) := by
  letI := kernelModule π hπ hI
  intro coeff coeff' hm hm' z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c a =>
    obtain ⟨b, rfl⟩ := hq c
    rw [hm, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hcomm, hm', map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem kernel_mul_zero (q : B →+* C) (hI : RingHom.ker q * RingHom.ker q = ⊥)
    {x y : B} (hx : q x = 0) (hy : q y = 0) : x * y = 0 := by
  have h := Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)
  rwa [hI, Ideal.mem_bot] at h

private theorem isUnit_of_squareZero_reduction (q : B →+* C) (hq : Function.Surjective q)
    (hI : RingHom.ker q * RingHom.ker q = ⊥) {b : B} (hb : IsUnit (q b)) : IsUnit b := by
  obtain ⟨u, hu⟩ := hb
  obtain ⟨c, hc⟩ := hq ↑u⁻¹
  let x := b * c - 1
  have hx : q x = 0 := by
    change q (b * c - 1) = 0
    rw [map_sub, map_mul, ← hu, hc, Units.mul_inv, map_one, sub_self]
  have hxx := kernel_mul_zero q hI hx hx
  refine isUnit_iff_exists_inv.mpr ⟨c * (1 - x), ?_⟩
  calc
    b * (c * (1 - x)) = (1 + x) * (1 - x) := by dsimp only [x]; ring
    _ = 1 - x * x := by ring
    _ = 1 := by rw [hxx, sub_zero]

private theorem sub_one_mul_add (q : B →+* C) (hI : RingHom.ker q * RingHom.ker q = ⊥)
    {x y : B} (hx : q x = 1) (hy : q y = 1) :
    x * y - 1 = (x - 1) + (y - 1) := by
  have hxy : (x - 1) * (y - 1) = 0 := kernel_mul_zero q hI
    (by rw [map_sub, hx, map_one, sub_self]) (by rw [map_sub, hy, map_one, sub_self])
  calc
    x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) := by ring
    _ = _ := by rw [hxy, zero_add]

private theorem coefficient_add_of_transition_mul (q : B →+* C)
    (hI : RingHom.ker q * RingHom.ker q = ⊥) {x y z : B}
    (hx : q x = 1) (hy : q y = 1) (hxyz : x * y = z)
    {N : Type u} [AddMonoid N] (coeff : N →+ B) (hcoeff : Function.Injective coeff)
    {a b c : N} (ha : coeff a = x - 1) (hb : coeff b = y - 1) (hc : coeff c = z - 1) :
    a + b = c := by
  apply hcoeff
  rw [map_add, ha, hb, hc, ← hxyz, sub_one_mul_add q hI hx hy]

private theorem correct_transition (q : B →+* C) (hI : RingHom.ker q * RingHom.ker q = ⊥)
    {u a b : B} (hu : q u = 1) (ha : q a = 0) (h : u - 1 = b - a) :
    u * (1 + a) = 1 + b := by
  have hqa : q (1 + a) = 1 := by rw [map_add, map_one, ha, add_zero]
  have hmul := sub_one_mul_add q hI hu hqa
  have he : (u * (1 + a)) - 1 = (1 + b) - 1 := by
    rw [hmul, h]
    ring
  simpa only [sub_add_cancel] using congrArg (fun t : B => t + 1) he

#print axioms kernel_torsion
#print axioms kernelModule
#print axioms kernelModule_smul
#print axioms quotientTensorEquiv
#print axioms quotientTensorEquiv_tmul
#print axioms reduction_surj_ker_of_isPushout
#print axioms exists_reductionCoefficient
#print axioms reductionCoefficient_natural
#print axioms kernel_mul_zero
#print axioms isUnit_of_squareZero_reduction
#print axioms sub_one_mul_add
#print axioms coefficient_add_of_transition_mul
#print axioms correct_transition

end HodgeLean.Foundations.Library.Families.RelativeCubeSquareZeroCoefficients
