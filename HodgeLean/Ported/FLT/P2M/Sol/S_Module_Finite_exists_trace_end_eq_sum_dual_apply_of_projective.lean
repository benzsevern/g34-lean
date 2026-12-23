/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective

set_option autoImplicit false

universe u v

open scoped BigOperators

namespace TraceDual

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

theorem sum_dual_apply_eq
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    {n' : ℕ} (y : Fin n' → M) (ψ : Fin n' → (M →ₗ[A] A)) (hyψ : ∀ m : M, ∑ j, ψ j m • y j = m)
    (f : M →ₗ[A] M) :
    ∑ j, ψ j (f (y j)) = ∑ i, φ i (f (x i)) := by
  calc ∑ j, ψ j (f (y j)) = ∑ j, ψ j (∑ i, φ i (f (y j)) • x i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hxφ]
    _ = ∑ j, ∑ i, φ i (f (y j)) * ψ j (x i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, ψ j (x i) * φ i (f (y j)) := by
        rw [Finset.sum_comm]
        simp only [mul_comm]
    _ = ∑ i, φ i (f (∑ j, ψ j (x i) • y j)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, φ i (f (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hyψ]

variable [Module.Finite A M] [Module.Projective A M]

theorem exists_dual_family :
    ∃ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)), ∀ m : M, ∑ i, φ i m • x i = m := by
  obtain ⟨n, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  refine ⟨n, fun i => π (Pi.single i 1), fun i => (LinearMap.proj i).comp s, fun m => ?_⟩
  have hsum : ∑ i, (s m i) • (Pi.single i (1 : A) : Fin n → A) = s m := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, eq_comm]
  calc ∑ i, ((LinearMap.proj i).comp s) m • π (Pi.single i 1)
        = π (∑ i, (s m i) • (Pi.single i (1 : A) : Fin n → A)) := by
          simp only [map_sum, map_smul, LinearMap.coe_comp, Function.comp_apply,
            LinearMap.coe_proj, Function.eval]
    _ = m := by rw [hsum, ← LinearMap.comp_apply, hπs, LinearMap.id_apply]

end TraceDual

public theorem solution
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ τ : (M →ₗ[A] M) →ₗ[A] A,
      ∀ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)),
        (∀ m : M, ∑ i, φ i m • x i = m) →
          ∀ f : M →ₗ[A] M, τ f = ∑ i, φ i (f (x i)) := by
  obtain ⟨n₀, y, ψ, hyψ⟩ := TraceDual.exists_dual_family (A := A) (M := M)
  refine ⟨{ toFun := fun f => ∑ j, ψ j (f (y j))
            map_add' := fun f g => by simp [Finset.sum_add_distrib]
            map_smul' := fun a f => by simp [Finset.mul_sum] }, ?_⟩
  intro n x φ hxφ f
  exact TraceDual.sum_dual_apply_eq x φ hxφ y ψ hyψ f
