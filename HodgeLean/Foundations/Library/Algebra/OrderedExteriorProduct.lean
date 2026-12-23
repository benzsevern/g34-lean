module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Ordered products in exterior algebras -/

noncomputable section

namespace HodgeLean.Foundations.Program

/-- The tensor `Γ = w ⊠ ⊠_j Z_j` in the exterior algebra of `M × ∏_j N_j`, the product of the
images of `w ∈ ⋀ M` and of each `Z_j ∈ ⋀ N_j`, in the order of the factors.
Source: G32 v0.16, proof of Proposition 4.6, paragraph "The correspondence" (`Γ`). -/
def g32c_gammaAbs {M : Type*} [AddCommGroup M] [Module ℂ M] {r : ℕ} {N : Fin r → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)] (w : ExteriorAlgebra ℂ M)
    (Z : ∀ j, ExteriorAlgebra ℂ (N j)) : ExteriorAlgebra ℂ (M × ∀ j, N j) :=
  ExteriorAlgebra.map (LinearMap.inl ℂ M (∀ j, N j)) w *
    (List.ofFn fun j => ExteriorAlgebra.map
      (LinearMap.inr ℂ M (∀ j, N j) ∘ₗ LinearMap.single ℂ N j) (Z j)).prod

example {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Fin 0 → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)] (w : ExteriorAlgebra ℂ M)
    (Z : ∀ j, ExteriorAlgebra ℂ (N j)) :
    g32c_gammaAbs w Z = ExteriorAlgebra.map (LinearMap.inl ℂ M (∀ j, N j)) w := by
  simp [g32c_gammaAbs]

/-- The action of a family of endomorphisms of the factors on the exterior algebra of their sum.
Source: G32 v0.16, proof of Proposition 4.6 (the action of `U` on `H*(B × A_ρ) = ⋀ H¹`). -/
def g32c_factorAction {M : Type*} [AddCommGroup M] [Module ℂ M] {r : ℕ} {N : Fin r → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)] (uM : Module.End ℂ M)
    (uN : ∀ j, Module.End ℂ (N j)) : ExteriorAlgebra ℂ (M × ∀ j, N j) →ₐ[ℂ]
      ExteriorAlgebra ℂ (M × ∀ j, N j) :=
  ExteriorAlgebra.map (LinearMap.prodMap uM (LinearMap.pi fun j => uN j ∘ₗ LinearMap.proj j))

example {M : Type*} [AddCommGroup M] [Module ℂ M] {r : ℕ} {N : Fin r → Type*}
    [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)] (x : ExteriorAlgebra ℂ (M × ∀ j, N j)) :
    g32c_factorAction (N := N) LinearMap.id (fun _ => LinearMap.id) x = x := by
  simp [g32c_factorAction]

section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {r : ℕ} {N : Fin r → Type*}
  [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]

theorem g32c_map_map {P Q R : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup R] [Module ℂ R] (f : P →ₗ[ℂ] Q) (g : Q →ₗ[ℂ] R) (x : ExteriorAlgebra ℂ P) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f x) = ExteriorAlgebra.map (g ∘ₗ f) x := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

theorem g32c_factorAction_gammaAbs (uM : Module.End ℂ M) (uN : ∀ j, Module.End ℂ (N j))
    (w : ExteriorAlgebra ℂ M) (Z : ∀ j, ExteriorAlgebra ℂ (N j)) :
    g32c_factorAction uM uN (g32c_gammaAbs w Z) =
      g32c_gammaAbs (ExteriorAlgebra.map uM w) fun j => ExteriorAlgebra.map (uN j) (Z j) := by
  simp only [g32c_factorAction, g32c_gammaAbs, map_mul, map_list_prod, List.map_ofFn]
  congr 1
  · rw [g32c_map_map, g32c_map_map]
    congr 1
    ext x
    simp
  · congr 1
    congr 1
    funext j
    simp only [Function.comp_apply]
    rw [g32c_map_map, g32c_map_map]
    congr 2
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.inr_apply,
      LinearMap.coe_single, map_zero, Prod.mk.injEq, true_and]
    funext i
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact Pi.apply_single (fun i => uN i) (fun i => map_zero _) j x i

theorem g32c_prod_ofFn_smul {B : Type*} [Ring B] [Algebra ℂ B] :
    ∀ (n : ℕ) (d : Fin n → ℂ) (x : Fin n → B),
      (List.ofFn fun j => d j • x j).prod = (∏ j, d j) • (List.ofFn x).prod
  | 0, _, _ => by simp
  | n + 1, d, x => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      g32c_prod_ofFn_smul n (fun j => d j.succ) (fun j => x j.succ), smul_mul_smul_comm,
      Fin.prod_univ_succ]

theorem g32c_gammaAbs_smul (a : ℂ) (b : Fin r → ℂ) (w : ExteriorAlgebra ℂ M)
    (Z : ∀ j, ExteriorAlgebra ℂ (N j)) :
    g32c_gammaAbs (a • w) (fun j => b j • Z j) = (a * ∏ j, b j) • g32c_gammaAbs w Z := by
  simp only [g32c_gammaAbs, map_smul]
  rw [g32c_prod_ofFn_smul r b, smul_mul_smul_comm]

end

end HodgeLean.Foundations.Program
