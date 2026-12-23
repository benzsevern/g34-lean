/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_IsBaseChange_exists_dual_comp_eq_algebraMap_and_sum_smul_eq.lean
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

namespace P2MW.S_IsBaseChange_exists_dual_comp_eq_algebraMap_and_sum_smul_eq

set_option autoImplicit false

universe u v w w'

open scoped BigOperators

public theorem solution
    {A : Type u} [CommRing A] {A' : Type v} [CommRing A'] [Algebra A A']
    {M : Type w} [AddCommGroup M] [Module A M]
    {M' : Type w'} [AddCommGroup M'] [Module A M'] [Module A' M'] [IsScalarTower A A' M']
    (f : M →ₗ[A] M') (hf : IsBaseChange A' f)
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) :
    ∃ φ' : Fin n → (M' →ₗ[A'] A'),
      (∀ (i : Fin n) (m : M), φ' i (f m) = algebraMap A A' (φ i m)) ∧
        ∀ m' : M', ∑ i, φ' i m' • f (x i) = m' := by
  let φ' : Fin n → (M' →ₗ[A'] A') := fun i => hf.lift ((Algebra.linearMap A A').comp (φ i))
  have hφ' : ∀ (i : Fin n) (m : M), φ' i (f m) = algebraMap A A' (φ i m) := fun i m =>
    hf.lift_eq _ _
  refine ⟨φ', hφ', fun m' => ?_⟩
  induction m' using hf.inductionOn with
  | tmul m =>
      calc ∑ i, φ' i (f m) • f (x i) = ∑ i, f (φ i m • x i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hφ', algebraMap_smul, map_smul]
        _ = f m := by rw [← map_sum, hxφ]
  | smul s m' ih =>
      conv_rhs => rw [← ih]
      simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]
  | add m₁ m₂ ih₁ ih₂ =>
      conv_rhs => rw [← ih₁, ← ih₂]
      simp only [map_add, add_smul, Finset.sum_add_distrib]
