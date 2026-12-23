/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AdicCompletion_isNoetherianRing_and_exists_isLocalRing_maximalIdeal_eq_map_of_isMaximal.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AdicCompletion_isNoetherianRing_and_exists_isLocalRing_maximalIdeal_eq_map_of_isMaximal

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

attribute [-instance] AdicCompletion.instIsLocalRingMaximalIdeal

set_option autoImplicit false

theorem AdicCompletion.isNoetherianRing_and_exists_isLocalRing_maximalIdeal_eq_map_of_isMaximal
    {C : Type*} [CommRing C] [IsNoetherianRing C] (𝔫 : Ideal C) [𝔫.IsMaximal] :
    IsNoetherianRing (AdicCompletion 𝔫 C) ∧
    ∃ _ : IsLocalRing (AdicCompletion 𝔫 C),
      IsLocalRing.maximalIdeal (AdicCompletion 𝔫 C) = 𝔫.map (algebraMap C (AdicCompletion 𝔫 C)) ∧
      IsAdicComplete (IsLocalRing.maximalIdeal (AdicCompletion 𝔫 C)) (AdicCompletion 𝔫 C) ∧
      (IsLocalRing.maximalIdeal (AdicCompletion 𝔫 C)).comap (algebraMap C (AdicCompletion 𝔫 C)) = 𝔫 ∧
      Function.Surjective ((IsLocalRing.residue (AdicCompletion 𝔫 C)).comp (algebraMap C (AdicCompletion 𝔫 C))) := by p2m_exact_reverting @_root_.P2MW.S_AdicCompletion_isNoetherianRing_and_exists_isLocalRing_maximalIdeal_eq_map_of_isMaximal.solution
