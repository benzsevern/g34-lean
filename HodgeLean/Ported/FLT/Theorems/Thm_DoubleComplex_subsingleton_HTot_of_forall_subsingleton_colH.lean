/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_DoubleComplex_subsingleton_HTot_of_forall_subsingleton_colH.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_DoubleComplex
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_DoubleComplex_subsingleton_HTot_of_forall_subsingleton_colH

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

theorem DoubleComplex.subsingleton_HTot_of_forall_subsingleton_colH
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R)
    (h : ∀ p q : ℕ, Subsingleton (DoubleComplex.colH D p q)) (n : ℕ) :
    Subsingleton (DoubleComplex.HTot D n) := by p2m_exact_reverting @_root_.P2MW.S_DoubleComplex_subsingleton_HTot_of_forall_subsingleton_colH.solution
