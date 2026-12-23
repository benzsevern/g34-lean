/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgHom_existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap.lean
Source: anthropics/fermats-last-theorem (2026), commit 6e837e75, theorem `AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap` (the file above).
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgHom_existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap

set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u v x
theorem AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap
    {𝒪 : Type u} [CommRing 𝒪] {R : Type v} [CommRing R] [Algebra 𝒪 R] (πR : R →ₐ[𝒪] 𝒪)
    {N : Type x} [AddCommGroup N] [Module 𝒪 N] [Module 𝒪ᵐᵒᵖ N] [IsCentralScalar 𝒪 N]
    (f : (RingHom.ker πR).Cotangent →ₗ[𝒪] N) :
    ∃! ψ : R →ₐ[𝒪] TrivSqZeroExt 𝒪 N, (∀ r : R, (ψ r).fst = πR r) ∧
      ∀ a : RingHom.ker πR, (ψ (a : R)).snd = f ((RingHom.ker πR).toCotangent a) := by p2m_exact_reverting @_root_.P2MW.S_AlgHom_existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap.solution
