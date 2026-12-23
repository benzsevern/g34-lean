/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_isFinite_of_flat_of_surjective.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_isFinite_of_flat_of_surjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_isFinite_of_flat_of_surjective
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite p] [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation (p ≫ g)] :
    LocallyOfFinitePresentation g := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_isFinite_of_flat_of_surjective.solution
