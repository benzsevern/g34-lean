/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_equalizerLocus_isClosedImmersion_of_isSeparated.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_equalizerLocus_isClosedImmersion_of_isSeparated

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.exists_equalizerLocus_isClosedImmersion_of_isSeparated
    {B X Y : Scheme.{u}} (πX : X ⟶ B) (πY : Y ⟶ B) (hY : IsSeparated πY)
    {ι : Type v} [Fintype ι] (a b : ι → (X ⟶ Y))
    (ha : ∀ i, a i ≫ πY = πX) (hb : ∀ i, b i ≫ πY = πX) :
    ∃ (E : Scheme.{u}) (m : E ⟶ X), IsClosedImmersion m ∧
      (∀ i, m ≫ a i = m ≫ b i) ∧
      (∀ (T : Scheme.{u}) (g : T ⟶ X), (∀ i, g ≫ a i = g ≫ b i) → ∃! g' : T ⟶ E, g' ≫ m = g) ∧
      (LocallyOfFinitePresentation (pullback.diagonal πY) → LocallyOfFinitePresentation m) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_equalizerLocus_isClosedImmersion_of_isSeparated.solution
