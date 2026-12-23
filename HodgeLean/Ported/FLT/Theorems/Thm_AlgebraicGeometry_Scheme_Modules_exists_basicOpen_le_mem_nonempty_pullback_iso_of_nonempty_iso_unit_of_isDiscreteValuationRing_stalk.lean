/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk
    {X : Scheme.{0}} (t : Γ(X, ⊤)) (ξ : X)
    [IsDomain (X.presheaf.stalk ξ)] [IsDiscreteValuationRing (X.presheaf.stalk ξ)]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = Ideal.span {X.presheaf.Γgerm ξ t})
    (L L' : X.Modules) (W : X.Opens) (hξ : ξ ∈ W)
    (hLW : Nonempty ((Scheme.Modules.pullback W.ι).obj L ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (hL'W : Nonempty ((Scheme.Modules.pullback W.ι).obj L' ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (h : Nonempty ((Scheme.Modules.pullback (X.basicOpen t).ι).obj L ≅ (Scheme.Modules.pullback (X.basicOpen t).ι).obj L')) :
    ∃ V : X.Opens, X.basicOpen t ≤ V ∧ ξ ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj L ≅ (Scheme.Modules.pullback V.ι).obj L') := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_le_mem_nonempty_pullback_iso_of_nonempty_iso_unit_of_isDiscreteValuationRing_stalk.solution
