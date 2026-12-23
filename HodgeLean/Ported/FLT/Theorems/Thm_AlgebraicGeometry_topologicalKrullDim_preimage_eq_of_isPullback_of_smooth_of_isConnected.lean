/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected"

theorem AlgebraicGeometry.topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected
    {X S X' S' : Scheme.{0}} (f : X ⟶ S) (hs : Smooth f) (b : S' ⟶ S) (f' : X' ⟶ S') (g : X' ⟶ X)
    (hg : IsPullback g f' f b) (s' : ↥S') (hconn : _root_.IsConnected (f.base ⁻¹' {b.base s'})) :
    topologicalKrullDim ↥(f'.base ⁻¹' {s'}) = topologicalKrullDim ↥(f.base ⁻¹' {b.base s'}) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected.solution
