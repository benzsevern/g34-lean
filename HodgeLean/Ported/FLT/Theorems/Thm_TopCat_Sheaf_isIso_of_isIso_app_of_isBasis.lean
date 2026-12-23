/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_TopCat_Sheaf_isIso_of_isIso_app_of_isBasis.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_TopCat_Sheaf_isIso_of_isIso_app_of_isBasis

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u v w u'

open CategoryTheory Opposite TopologicalSpace

theorem TopCat.Sheaf.isIso_of_isIso_app_of_isBasis {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    {ι : Type u'} {B : ι → Opens X} (hB : Opens.IsBasis (Set.range B)) {F G : TopCat.Sheaf C X} (φ : F ⟶ G)
    (h : ∀ i, IsIso (φ.1.app (op (B i)))) : IsIso φ := by p2m_exact_reverting @_root_.P2MW.S_TopCat_Sheaf_isIso_of_isIso_app_of_isBasis.solution
