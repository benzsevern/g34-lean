/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Subalgebra_exists_fg_le_forall_comap_inclusion_mem_of_isOpen.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Subalgebra_exists_fg_le_forall_comap_inclusion_mem_of_isOpen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

theorem Subalgebra.exists_fg_le_forall_comap_inclusion_mem_of_isOpen
    {S : Type u} [CommRing S] (S₀ : Subalgebra ℤ S) (h₀ : S₀.FG)
    (U : Set (PrimeSpectrum ↥S₀)) (hU : IsOpen U)
    (hUS : ∀ p : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap ↥S₀ S) p ∈ U) :
    ∃ (S₁ : Subalgebra ℤ S) (h : S₀ ≤ S₁), S₁.FG ∧
      ∀ q : PrimeSpectrum ↥S₁, PrimeSpectrum.comap (Subalgebra.inclusion h).toRingHom q ∈ U := by p2m_exact_reverting @_root_.P2MW.S_Subalgebra_exists_fg_le_forall_comap_inclusion_mem_of_isOpen.solution
