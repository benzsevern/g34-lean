/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Smooth_exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Smooth_exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Smooth.exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (hirr : IsIrreducible (f.base ⁻¹' {IsLocalRing.closedPoint R})) :
    ∃ ξ : X, f.base ξ = IsLocalRing.closedPoint R ∧
      (∀ Z ∈ irreducibleComponents {x : X // f.base x = IsLocalRing.closedPoint R}, ∃ z ∈ Z, z.1 = ξ) ∧
      ∃ _ : IsDomain (X.presheaf.stalk ξ), IsDiscreteValuationRing (X.presheaf.stalk ξ) ∧
        IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) =
          Ideal.span {X.presheaf.Γgerm ξ (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ))} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Smooth_exists_isDiscreteValuationRing_stalk_maximalIdeal_eq_span_germ_of_isIrreducible_fibre.solution
