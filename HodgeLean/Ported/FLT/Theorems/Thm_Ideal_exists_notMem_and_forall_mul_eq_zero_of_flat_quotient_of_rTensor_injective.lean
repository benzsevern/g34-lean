/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Ideal_exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Ideal_exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open TensorProduct

theorem Ideal.exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective
    {R A K : Type u} [CommRing R] [CommRing A] [Algebra R A] [Field K] [Algebra R K]
    (J : Ideal A) (hJ : J.FG) [Module.Flat R (A ⧸ J)]
    (𝔭 : Ideal A) [𝔭.IsPrime] (hK : RingHom.ker (algebraMap R K) = 𝔭.comap (algebraMap R A))
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ R J).toLinearMap.rTensor K)) :
    ∃ s : A, s ∉ 𝔭 ∧ ∀ j ∈ J, s * j = 0 := by p2m_exact_reverting @_root_.P2MW.S_Ideal_exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective.solution
