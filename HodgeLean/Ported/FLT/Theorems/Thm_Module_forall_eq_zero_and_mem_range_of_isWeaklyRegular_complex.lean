/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Module_forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Module_forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open TensorProduct

theorem Module.forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex
    (R : Type u) [CommRing R] (rs : List R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (hreg : ∀ i, RingTheory.Sequence.IsWeaklyRegular (K i) rs)
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (htors0 : ∃ N : ℕ, ∀ a ∈ Ideal.ofList rs ^ N, ∀ z : K 0, δ 0 z = 0 → a • z = 0)
    (htors : ∀ i, ∃ N : ℕ, ∀ a ∈ Ideal.ofList rs ^ N, ∀ z : K (i + 1), δ (i + 1) z = 0 →
      a • z ∈ LinearMap.range (δ i)) :
    (0 < rs.length → ∀ z : K 0, δ 0 z = 0 → z = 0) ∧
      ∀ i : ℕ, i + 1 < rs.length → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i) := by p2m_exact_reverting @_root_.P2MW.S_Module_forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex.solution
