/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Module_End_eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Module_End_eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

theorem Module.End.eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul
    {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 1 ≤ a) (ha2 : p = 2 → 2 ≤ a)
    (htf : ∀ x : M, p • x = 0 → x = 0)
    (hsep : ∀ x : M, (∀ n : ℕ, ∃ y : M, x = p ^ n • y) → x = 0)
    (u : M →ₗ[R] M) (m : ℕ) (hm : m ≠ 0) (hu : u ^ m = 1)
    (hcong : ∀ x : M, ∃ y : M, u x - x = p ^ a • y) :
    u = 1 := by p2m_exact_reverting @_root_.P2MW.S_Module_End_eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul.solution
