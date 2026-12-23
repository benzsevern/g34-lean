/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_isFinite_of_isProper_of_finite_setOf_comp_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_isFinite_of_isProper_of_finite_setOf_comp_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory AlgebraicGeometry NeronModelInfra

theorem AlgebraicGeometry.isFinite_of_isProper_of_finite_setOf_comp_eq
    {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType πX] [IsSeparated πX] [IsProper πY]
    (π : Y ⟶ X) (hπ : π ≫ πX = πY)
    (hfib : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πX,
      {y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πY | y.1 ≫ π = x.1}.Finite) :
    IsFinite π := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_isFinite_of_isProper_of_finite_setOf_comp_eq.solution
