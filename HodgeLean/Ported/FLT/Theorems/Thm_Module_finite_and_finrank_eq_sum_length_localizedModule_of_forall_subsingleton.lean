/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Module_finite_and_finrank_eq_sum_length_localizedModule_of_forall_subsingleton.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Module_finite_and_finrank_eq_sum_length_localizedModule_of_forall_subsingleton

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

theorem Module.finite_and_finrank_eq_sum_length_localizedModule_of_forall_subsingleton
    (k : Type u) [Field k] [IsAlgClosed k]
    (S : Type u) [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (H : Type u) [AddCommGroup H] [Module S H] [Module k H] [IsScalarTower k S H] [Module.Finite S H]
    (T : Finset (MaximalSpectrum S))
    (hT : ∀ 𝔪 : MaximalSpectrum S, 𝔪 ∉ T → Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl H)) :
    Module.Finite k H ∧ IsFiniteLength S H ∧
      (Module.finrank k H : ℕ∞) =
        ∑ 𝔪 ∈ T, Module.length (Localization.AtPrime 𝔪.asIdeal) (LocalizedModule 𝔪.asIdeal.primeCompl H) := by p2m_exact_reverting @_root_.P2MW.S_Module_finite_and_finrank_eq_sum_length_localizedModule_of_forall_subsingleton.solution
