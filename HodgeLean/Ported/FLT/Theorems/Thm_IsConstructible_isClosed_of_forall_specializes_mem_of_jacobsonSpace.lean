/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_IsConstructible_isClosed_of_forall_specializes_mem_of_jacobsonSpace.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_IsConstructible_isClosed_of_forall_specializes_mem_of_jacobsonSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open Topology

theorem IsConstructible.isClosed_of_forall_specializes_mem_of_jacobsonSpace
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    {C : Set X} (hC : IsConstructible C)
    (h : ∀ x ∈ C, ∀ y : X, x ⤳ y → IsClosed ({y} : Set X) → y ∈ C) :
    IsClosed C := by p2m_exact_reverting @_root_.P2MW.S_IsConstructible_isClosed_of_forall_specializes_mem_of_jacobsonSpace.solution
