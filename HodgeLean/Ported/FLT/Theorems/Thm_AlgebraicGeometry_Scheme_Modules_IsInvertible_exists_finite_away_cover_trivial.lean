/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_finite_away_cover_trivial.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_finite_away_cover_trivial

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_finite_away_cover_trivial
    {S : Type u} [CommRing S] (N : (Spec (CommRingCat.of S)).Modules) (hN : Scheme.Modules.IsInvertible N) :
    ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧
      (∀ i, Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))))).obj N ≅
        SheafOfModules.unit (Spec (CommRingCat.of (Localization.Away (r i)))).ringCatSheaf)) ∧
      Module.FaithfullyFlat S (∀ i : Fin k, Localization.Away (r i)) ∧

      Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i)))))).obj N ≅
        SheafOfModules.unit (Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))).ringCatSheaf) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_finite_away_cover_trivial.solution
