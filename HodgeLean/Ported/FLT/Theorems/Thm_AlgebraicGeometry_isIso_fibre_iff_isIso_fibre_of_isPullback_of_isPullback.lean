/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback
    {X Y Z X' Y' Z' : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (p' : Z' ⟶ Y') (q' : X' ⟶ Y') (h' : Z' ⟶ X') (w' : h' ≫ q' = p')
    (π : Y' ⟶ Y) (πZ : Z' ⟶ Z) (πX : X' ⟶ X)
    (hZ : IsPullback πZ p' p π) (hX : IsPullback πX q' q π) (hh : h' ≫ πX = πZ ≫ h) (y' : Y') :
    IsIso (pullback.map p' (Y'.fromSpecResidueField y') q' (Y'.fromSpecResidueField y') h' (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w']) (by rw [Category.comp_id, Category.id_comp])) ↔
      IsIso (pullback.map p (Y.fromSpecResidueField (π.base y')) q (Y.fromSpecResidueField (π.base y')) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback.solution
