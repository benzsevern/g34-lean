/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_RelTangentPoints_existsUnique_comp_openInclusion_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroRelTangent
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_RelTangentPoints_existsUnique_comp_openInclusion_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
theorem AlgebraicGeometry.RelTangentPoints.existsUnique_comp_openInclusion_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (pt : Spec (CommRingCat.of k) ⟶ X)
    (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    {Z₀ Z : Scheme.{u}} (f₀ : Z₀ ⟶ Spec (CommRingCat.of k))
    (q₁ : Z ⟶ Z₀) (q₂ : Z ⟶ SquareZero.spec k V) (hZ : IsPullback q₁ q₂ f₀ (SquareZero.toBase k V))
    (w : RelTangentPoints x pt V f₀ q₁ q₂ hZ)
    (U : X.Opens) (p₁ : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u})) (hp₁ : p₁ ≫ U.ι = pt) :
    ∃! w₁ : Z ⟶ (U : Scheme.{u}), w₁ ≫ U.ι = w.1 := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_RelTangentPoints_existsUnique_comp_openInclusion_eq.solution
