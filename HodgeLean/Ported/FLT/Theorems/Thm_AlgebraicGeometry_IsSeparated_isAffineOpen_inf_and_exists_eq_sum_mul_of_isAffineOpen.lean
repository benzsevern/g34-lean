/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_IsSeparated_isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_IsSeparated_isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite

theorem AlgebraicGeometry.IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [IsAffine Y]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) ∧
    ∀ c : Γ(X, U ⊓ V), ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(X, V)),
      c = ∑ i : Fin n, X.presheaf.map (homOfLE inf_le_left).op (a i) * X.presheaf.map (homOfLE inf_le_right).op (b i) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_IsSeparated_isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen.solution
