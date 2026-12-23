/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AdjoinRoot_isUnit_one_sub_root_pow_of_isUnit_of_not_dvd.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AdjoinRoot_isUnit_one_sub_root_pow_of_isUnit_of_not_dvd

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open Polynomial

universe u

theorem AdjoinRoot.isUnit_one_sub_root_pow_of_isUnit_of_not_dvd
    (𝒪 : Type u) [CommRing 𝒪] (m : ℕ) (hm : IsUnit ((m : ℕ) : 𝒪)) (j : ℕ) (hj : ¬ m ∣ j) :
    IsUnit (1 - AdjoinRoot.root (cyclotomic m 𝒪) ^ j) := by p2m_exact_reverting @_root_.P2MW.S_AdjoinRoot_isUnit_one_sub_root_pow_of_isUnit_of_not_dvd.solution
