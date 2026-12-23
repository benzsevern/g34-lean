/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen
    {R : Type u} [CommRing R] {X Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (g : X ⟶ Y) (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (t : Γ(X, U ⊓ g ⁻¹ᵁ V)) :
    ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(Y, V)),
      t = ∑ k, (X.presheaf.map (homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U)).op).hom (a k) *
            (g.appLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).hom (b k) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen.solution
