/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_cover_isPullback_of_isPullback_of_iso.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_cover_isPullback_of_isPullback_of_iso

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_cover_isPullback_of_isPullback_of_iso
    {g d n : ℕ} {S' : Type} [CommRing S'] (v w : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.Iso v w) :
    ∃ (m : ℕ) (r : Fin m → S'), Ideal.span (Set.range r) = ⊤ ∧
      ∀ (j : Fin m) (wj : PolarisedAbelianScheme g d n (Localization.Away (r j))),
        PolarisedAbelianScheme.IsPullback (algebraMap S' (Localization.Away (r j))) w wj →
        PolarisedAbelianScheme.IsPullback (algebraMap S' (Localization.Away (r j))) v wj := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_cover_isPullback_of_isPullback_of_iso.solution
