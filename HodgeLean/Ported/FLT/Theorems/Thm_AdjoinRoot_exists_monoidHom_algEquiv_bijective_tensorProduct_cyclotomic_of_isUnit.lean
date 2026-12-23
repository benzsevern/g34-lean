/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AdjoinRoot_exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AdjoinRoot_exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open Polynomial TensorProduct

universe u

theorem AdjoinRoot.exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit
    (𝒪 : Type u) [CommRing 𝒪] (m : ℕ) (hm : IsUnit ((m : ℕ) : 𝒪)) :
    ∃ τ : (ZMod m)ˣ →* (AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)),
      (∀ a : (ZMod m)ˣ, τ a (AdjoinRoot.root (cyclotomic m 𝒪)) = AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val) ∧
      Function.Bijective fun x : AdjoinRoot (cyclotomic m 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic m 𝒪) => fun σ : (ZMod m)ˣ =>
        Algebra.TensorProduct.lmul' (S := AdjoinRoot (cyclotomic m 𝒪)) 𝒪
          (Algebra.TensorProduct.map (AlgHom.id 𝒪 (AdjoinRoot (cyclotomic m 𝒪)))
            ((τ σ : AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) :
              AdjoinRoot (cyclotomic m 𝒪) →ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) x) := by p2m_exact_reverting @_root_.P2MW.S_AdjoinRoot_exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit.solution
