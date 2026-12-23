/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_GradedOAlgebraToProj
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

public theorem solution
    {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens} (s : Γ(M, U))
    (hs : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V) (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W))
    (hg : AlgebraicGeometry.Scheme.Modules.IsFrameOn (g • M.presheaf.map (homOfLE hWU).op s) W) :
    IsUnit g := by
  have hb := hg (le_refl W) (le_refl W)
  have hid : ∀ t : Γ(M, W), M.presheaf.map (homOfLE (le_refl W)).op t = t := fun t => by
    rw [show (homOfLE (le_refl W)).op = 𝟙 (Opposite.op W) from rfl, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨g', hg'⟩ := hb.2 (M.presheaf.map (homOfLE hWU).op s)
  dsimp only at hg'
  rw [hid, smul_smul] at hg'
  have h1 : (g' * g) • M.presheaf.map (homOfLE hWU).op s =
      (1 : Γ(X, W)) • M.presheaf.map (homOfLE hWU).op s := by
    rw [hg', one_smul]
  have h2 : g' * g = 1 := (hs hWU hWV).1 h1
  exact isUnit_iff_exists_inv'.2 ⟨g', h2⟩
