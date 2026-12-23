/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_LinearMap_isOpen_setOf_bijective_baseChange_residueField_and_forall_bijective_baseChange_iff.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_LinearMap_isOpen_setOf_bijective_baseChange_residueField_and_forall_bijective_baseChange_iff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u v

open scoped TensorProduct

theorem LinearMap.isOpen_setOf_bijective_baseChange_residueField_and_forall_bijective_baseChange_iff
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
    {m : ℕ} (u : (Fin m → A) →ₗ[A] M) :
    IsOpen {𝔭 : PrimeSpectrum A | Function.Bijective (u.baseChange 𝔭.asIdeal.ResidueField)} ∧
    ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (u.baseChange B) ↔
        Set.range (PrimeSpectrum.comap (algebraMap A B)) ⊆
          {𝔭 : PrimeSpectrum A | Function.Bijective (u.baseChange 𝔭.asIdeal.ResidueField)} := by p2m_exact_reverting @_root_.P2MW.S_LinearMap_isOpen_setOf_bijective_baseChange_residueField_and_forall_bijective_baseChange_iff.solution
