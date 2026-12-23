/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

theorem AlgebraicGeometry.Scheme.exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant
    {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).asIso.hom ⁻¹ᵁ U = U) :
    ∃ (Y : Scheme.{u}) (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).asIso.hom ≫ π = π),
      IsIntegralHom π ∧ IsAffineHom π ∧ Function.Surjective π.base ∧
      (∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).asIso.hom.base x = x') ∧
      (∀ V : Y.Opens, Function.Injective (π.app V)) ∧
      (∀ V : Y.Opens, Set.range (π.app V) =
        {s | ∀ g : G, (ρ g).asIso.hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V)
          (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s}) ∧
      (∀ U : X.Opens, IsAffineOpen U → (∀ g : G, (ρ g).asIso.hom ⁻¹ᵁ U = U) →
        ∃ V : Y.Opens, IsAffineOpen V ∧ π ⁻¹ᵁ V = U) ∧
      (∀ (T : Scheme.{u}) (f : X ⟶ T), (∀ g : G, (ρ g).asIso.hom ≫ f = f) →
        ∃! f' : Y ⟶ T, π ≫ f' = f) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant.solution
