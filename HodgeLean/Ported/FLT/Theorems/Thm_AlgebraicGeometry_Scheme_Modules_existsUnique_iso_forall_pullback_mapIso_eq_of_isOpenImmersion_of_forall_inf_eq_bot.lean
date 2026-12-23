/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} {Y : ι → Scheme.{u}} (b : ∀ j, Y j ⟶ X)
    [∀ j, IsOpenImmersion (b j)]
    (hcov : ⨆ j, Scheme.Hom.opensRange (b j) = ⊤)
    (hdisj : ∀ j l, j ≠ l → Scheme.Hom.opensRange (b j) ⊓ Scheme.Hom.opensRange (b l) = ⊥)
    (e : ∀ j, (Scheme.Modules.pullback (b j)).obj M ≅ (Scheme.Modules.pullback (b j)).obj N) :
    ∃! φ : M ≅ N, ∀ j, (Scheme.Modules.pullback (b j)).mapIso φ = e j := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot.solution
