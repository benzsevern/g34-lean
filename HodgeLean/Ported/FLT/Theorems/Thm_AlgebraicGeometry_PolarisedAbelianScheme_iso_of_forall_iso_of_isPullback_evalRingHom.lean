/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem AlgebraicGeometry.PolarisedAbelianScheme.iso_of_forall_iso_of_isPullback_evalRingHom
    {g d n : ℕ} {k : ℕ} (R : Fin k → Type) [∀ i, CommRing (R i)]
    (w₁ w₂ : PolarisedAbelianScheme g d n (∀ i, R i))
    (v₁ v₂ : ∀ i, PolarisedAbelianScheme g d n (R i))
    (h₁ : ∀ i, PolarisedAbelianScheme.IsPullback (Pi.evalRingHom R i) w₁ (v₁ i))
    (h₂ : ∀ i, PolarisedAbelianScheme.IsPullback (Pi.evalRingHom R i) w₂ (v₂ i))
    (h : ∀ i, PolarisedAbelianScheme.Iso (v₁ i) (v₂ i)) :
    PolarisedAbelianScheme.Iso w₁ w₂ := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.solution
