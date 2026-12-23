/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_finite_flat_and_locally_eq_comp_of_free_of_quotient.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_isFinite_flat_etale_of_free_of_quotient
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_finite_flat_and_locally_eq_comp_of_free_of_quotient

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

public theorem solution
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).asIso.hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).asIso.hom ≫ π = π)
    (haff : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (hfib : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).asIso.hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).asIso.hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).asIso.hom = x → g = 1) :
    IsFinite π ∧ Flat π ∧ Etale π ∧ LocallyOfFinitePresentation π ∧
    (∀ {T : Scheme.{u}} (t₁ t₂ : T ⟶ X), t₁ ≫ π = t₂ ≫ π →
      ∀ p : T, ∃ (g : G) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ g).asIso.hom) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ X) (g : G), Nonempty T → t ≫ (ρ g).asIso.hom = t → g = 1)  := by
  obtain ⟨h1, h2, h3, h4⟩ := AlgebraicGeometry.Scheme.isFinite_flat_etale_of_free_of_quotient ρ hadm π hπ haff hsurj hfib hinj hrange hfree
  obtain ⟨h5, h6⟩ := AlgebraicGeometry.Scheme.exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient ρ hadm π hπ haff hsurj hfib hinj hrange hfree
  exact ⟨h1, h2, h3, h4, fun t₁ t₂ h p => h5 t₁ t₂ h p, fun t g hT h => h6 t g hT h⟩
