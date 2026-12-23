module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program

theorem g32rep_commute_aeval {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B] {a b : B}
    (h : Commute a b) (p : Polynomial R) : Commute a (Polynomial.aeval b p) := by
  induction p using Polynomial.induction_on with
  | C r => rw [Polynomial.aeval_C]; exact (Algebra.commutes r a).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n r hn =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact hn.mul_right h

theorem g32rep_aeval_intertwine {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {a : Module.End R M} {b : Module.End R N}
    (h : f ∘ₗ a = b ∘ₗ f) (p : Polynomial R) :
    f ∘ₗ Polynomial.aeval a p = Polynomial.aeval b p ∘ₗ f := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_eq_smul_id,
      Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.comp_id, LinearMap.id_comp]
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n r hn =>
    have ea : Polynomial.aeval a (Polynomial.C r * Polynomial.X ^ n * Polynomial.X) =
        Polynomial.aeval a (Polynomial.C r * Polynomial.X ^ n) ∘ₗ a := by
      rw [map_mul, Polynomial.aeval_X]; rfl
    have eb : Polynomial.aeval b (Polynomial.C r * Polynomial.X ^ n * Polynomial.X) =
        Polynomial.aeval b (Polynomial.C r * Polynomial.X ^ n) ∘ₗ b := by
      rw [map_mul, Polynomial.aeval_X]; rfl
    rw [pow_succ, ← mul_assoc, ea, eb, ← LinearMap.comp_assoc, hn, LinearMap.comp_assoc, h,
      LinearMap.comp_assoc]

theorem g32rep_baseChange_aeval {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : Module.End ℚ V) (p : Polynomial ℚ) :
    (Polynomial.aeval a p).baseChange ℂ = Polynomial.aeval (a.baseChange ℂ) p :=
  (Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℚ ℂ V) a p).symm

end HodgeLean.Foundations.Program
