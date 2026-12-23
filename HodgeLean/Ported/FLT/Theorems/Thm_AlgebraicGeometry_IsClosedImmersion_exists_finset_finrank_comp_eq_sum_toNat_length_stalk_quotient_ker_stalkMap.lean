/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_IsClosedImmersion_exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_IsClosedImmersion_exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed"

theorem AlgebraicGeometry.IsClosedImmersion.exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap
    (k : Type) [Field k] [IsAlgClosed k] {A K : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (κ : K ⟶ A) [IsClosedImmersion κ] [IsFinite (κ ≫ f)] :
    ∃ T : Finset K, (∀ y' : K, y' ∈ T) ∧ (∀ y' : K, IsClosed ({κ.base y'} : Set A)) ∧
      (((κ ≫ f).finrank (IsLocalRing.closedPoint k) : ℕ) : ℤ) =
        ∑ y' ∈ T, ((Module.length (A.presheaf.stalk (κ.base y'))
          ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom)).toNat : ℤ) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_IsClosedImmersion_exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap.solution
