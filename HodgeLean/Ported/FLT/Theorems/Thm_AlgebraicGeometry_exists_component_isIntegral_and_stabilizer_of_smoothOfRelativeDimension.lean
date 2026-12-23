/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension
    {k : Type u} [Field k] (M : Scheme.{u}) (πM : M ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n πM]
    (x : M) (G : Type u) [Group G] (ρ : G →* Aut M) :
    ∃ (C₀ : M.Opens) (G₀ : Subgroup G),
      IsClosed (C₀ : Set M) ∧ _root_.IsConnected (C₀ : Set M) ∧ x ∈ C₀ ∧ IsIntegral (C₀ : Scheme.{u}) ∧
      (∀ g : G, g ∈ G₀ ↔ (ρ g).asIso.hom ⁻¹ᵁ C₀ = C₀) ∧
      (∀ g : G, (ρ g).asIso.hom.base x ∈ C₀ → g ∈ G₀) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_component_isIntegral_and_stabilizer_of_smoothOfRelativeDimension.solution
