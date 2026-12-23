/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_isPullback_refl_comp_cancel_iso_symm_trans.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_PolarisedAbelianScheme_isPullback_refl_comp_cancel_iso_symm_trans

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

universe u

theorem AlgebraicGeometry.PolarisedAbelianScheme.isPullback_refl_comp_cancel_iso_symm_trans (g d n : ℕ) :
    (∀ (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.IsPullback (RingHom.id S) u u) ∧
    (∀ (S S' S'' : Type u) [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
        (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
        (u'' : PolarisedAbelianScheme g d n S''),
        PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.IsPullback ψ u' u'' →
          PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'') ∧
    (∀ (S S' S'' : Type u) [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
        (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
        (u'' : PolarisedAbelianScheme g d n S''),
        PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'' →
          PolarisedAbelianScheme.IsPullback ψ u' u'') ∧
    (∀ (S S' : Type u) [CommRing S] [CommRing S'] (φ : S →+* S')
        (u : PolarisedAbelianScheme g d n S) (u'₁ u'₂ : PolarisedAbelianScheme g d n S'),
        PolarisedAbelianScheme.IsPullback φ u u'₁ → PolarisedAbelianScheme.IsPullback φ u u'₂ →
          PolarisedAbelianScheme.IsPullback (RingHom.id S') u'₁ u'₂) ∧
    (∀ (S : Type u) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.IsPullback (RingHom.id S) u u' → PolarisedAbelianScheme.Iso u u') ∧
    (∀ (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S), PolarisedAbelianScheme.Iso u u) ∧
    (∀ (S : Type u) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.Iso u u' → PolarisedAbelianScheme.Iso u' u) ∧
    (∀ (S : Type u) [CommRing S] (u u' u'' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.Iso u u' → PolarisedAbelianScheme.Iso u' u'' → PolarisedAbelianScheme.Iso u u'') := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_isPullback_refl_comp_cancel_iso_symm_trans.solution
