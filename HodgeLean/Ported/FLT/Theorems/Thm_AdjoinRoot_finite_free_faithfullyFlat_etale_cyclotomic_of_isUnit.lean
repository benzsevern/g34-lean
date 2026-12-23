/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AdjoinRoot_finite_free_faithfullyFlat_etale_cyclotomic_of_isUnit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AdjoinRoot_finite_free_faithfullyFlat_etale_cyclotomic_of_isUnit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open Polynomial

universe u

theorem AdjoinRoot.finite_free_faithfullyFlat_etale_cyclotomic_of_isUnit
    (𝒪 : Type u) [CommRing 𝒪] (m : ℕ) (hm : IsUnit ((m : ℕ) : 𝒪)) :
    Module.Finite 𝒪 (AdjoinRoot (cyclotomic m 𝒪)) ∧ Module.Free 𝒪 (AdjoinRoot (cyclotomic m 𝒪)) ∧
      Module.FaithfullyFlat 𝒪 (AdjoinRoot (cyclotomic m 𝒪)) ∧ Algebra.Etale 𝒪 (AdjoinRoot (cyclotomic m 𝒪)) ∧
      (Nontrivial 𝒪 → Module.finrank 𝒪 (AdjoinRoot (cyclotomic m 𝒪)) = Nat.totient m) := by p2m_exact_reverting @_root_.P2MW.S_AdjoinRoot_finite_free_faithfullyFlat_etale_cyclotomic_of_isUnit.solution
