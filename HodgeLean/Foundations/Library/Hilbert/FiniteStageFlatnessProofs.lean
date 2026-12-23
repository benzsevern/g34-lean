module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import HodgeLean.Foundations.Library.Hilbert.Ported.FiniteSubalgebra
import HodgeLean.Foundations.Library.Hilbert.Ported.LocalCriterion
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

namespace FiniteStageFlatnessProofs

/-- The kernel of the tensor of an ideal inclusion has finitely many
generators over the Noetherian target ring.
Source: Stacks Project (2026), Lemma 10.128.3 (Tag 00R6), finite kernel step,
checked against source. -/
theorem ideal_baseChange_inclusion_ker_fg
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] (I : Ideal R) :
    (LinearMap.ker (I.subtype.baseChange S)).FG :=
  IsNoetherian.noetherian _

#print axioms ideal_baseChange_inclusion_ker_fg

private theorem quotient_tensor_flat_of_quotient_flat
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
    (hflat : let J := I.map (algebraMap R S)
      letI : Algebra (R ⧸ I) (S ⧸ J) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.Flat (R ⧸ I) (S ⧸ J)) :
    Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] S) := by
  let J := I.map (algebraMap R S)
  letI : Algebra (R ⧸ I) (S ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  letI : Module.Flat (R ⧸ I) (S ⧸ J) := hflat
  let e : ((R ⧸ I) ⊗[R] S) ≃ₗ[R] (S ⧸ J) :=
    (Algebra.TensorProduct.comm R (R ⧸ I) S).toLinearEquiv.trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv.restrictScalars R)
  exact Module.Flat.of_linearEquiv
    (e.extendScalarsOfSurjective (S := R ⧸ I) Ideal.Quotient.mk_surjective)

private theorem lTensor_injective_of_quotient_tensor_flat
    {R S Q₁ Q₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂]
    (I : Ideal R) [Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] S)]
    (g : Q₁ →ₗ[R] Q₂) (hg : Function.Injective g)
    (h₁ : Module.IsTorsionBySet R Q₁ I) (h₂ : Module.IsTorsionBySet R Q₂ I) :
    Function.Injective (g.lTensor S) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj]
  let A := R ⧸ I
  let M := A ⊗[R] S
  letI : Module A Q₁ := h₁.module
  letI : Module A Q₂ := h₂.module
  letI : IsScalarTower R A Q₁ := h₁.isScalarTower
  letI : IsScalarTower R A Q₂ := h₂.isScalarTower
  let g' : Q₁ →ₗ[A] Q₂ := g.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have h' : Function.Injective (g'.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap g' hg
  let e₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange R A A Q₁ S
  let e₂ := TensorProduct.AlgebraTensorModule.cancelBaseChange R A A Q₂ S
  have he (x : Q₁ ⊗[A] M) : e₂ (g'.rTensor M x) = g.rTensor S (e₁ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul q z =>
      induction z using TensorProduct.inductionOn with
      | tmul a s =>
        simp only [e₁, e₂, LinearMap.rTensor_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        exact congrArg (fun w : Q₂ => w ⊗ₜ[R] s) (g'.map_smul a q).symm
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  obtain ⟨x, rfl⟩ := e₁.surjective x
  obtain ⟨y, rfl⟩ := e₁.surjective y
  rw [← he, ← he] at hxy
  exact congrArg e₁ (h' (e₂.injective hxy))

theorem flat_of_ideal_rTensor_injective_of_quotient_flat_aux
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] (I : Ideal R) (hI : I ≠ ⊤)
    (hinj : Function.Injective (I.subtype.rTensor S)) :
    let J := I.map (algebraMap R S)
    letI : Algebra (R ⧸ I) (S ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    Module.Flat (R ⧸ I) (S ⧸ J) → Module.Flat R S := by
  dsimp only
  intro hflat
  letI := quotient_tensor_flat_of_quotient_flat I hflat
  have hIS : I.map (algebraMap R S) ≤ (⊥ : Ideal S).jacobson :=
    (Ideal.map_le_iff_le_comap.mpr (by
      rw [IsLocalRing.maximalIdeal_comap]
      exact IsLocalRing.le_maximalIdeal hI)).trans
        (IsLocalRing.maximalIdeal_le_jacobson _)
  have hI' : Function.Injective (I.subtype.lTensor S) :=
    (LinearMap.lTensor_inj_iff_rTensor_inj S I.subtype).mpr hinj
  exact AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_flat_of_comap_maximalIdeal_rTensor_injective.LocalFlatnessCriterionAtPrime.flat_of_torVanish_pow (S := S) I hIS
      (fun n _ _ _ hN =>
        AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_flat_of_comap_maximalIdeal_rTensor_injective.LocalFlatnessCriterionAtPrime.torVanish_of_torsion_pow I
              (fun _ _ _ _ _ _ g hg h₁ h₂ => lTensor_injective_of_quotient_tensor_flat I g hg h₁ h₂)
              hI' n hN)

#print axioms flat_of_ideal_rTensor_injective_of_quotient_flat_aux

theorem exists_fg_subalgebra_flat_tensorProduct_aux
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [IsNoetherianRing R]
    [Algebra.FinitePresentation R B] [Module.Flat A (A ⊗[R] B)] :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧ Module.Flat A₀ (A₀ ⊗[R] B) := by
  obtain ⟨A₀, hfg, _, hflat⟩ := AlgebraicCurves.Foundations.Algebra.Proofs.Module_Flat_exists_fg_subalgebra_flat_tensorProduct.FlatDescentGlobal.noetherian_case
      (R₀ := R) (R := A) (B₀ := B) ∅
  exact ⟨A₀, hfg, hflat⟩

#print axioms exists_fg_subalgebra_flat_tensorProduct_aux

end FiniteStageFlatnessProofs

end HodgeLean.Foundations.Library.Hilbert
