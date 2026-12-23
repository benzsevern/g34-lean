/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe u v

namespace HADM10

open TopologicalSpace

theorem mem_iInf_iff {X : Scheme.{u}} {ι : Type v} [Finite ι] (U : ι → X.Opens) (x : X) :
    x ∈ (⨅ i, U i) ↔ ∀ i, x ∈ U i := by
  constructor
  · intro h i; exact (iInf_le U i) h
  · intro h
    haveI := Fintype.ofFinite ι
    rw [← Finset.inf_univ_eq_iInf]
    simp only [← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    simpa using h

end HADM10

public theorem solution
    {B : Type u} [CommRing B] {X : Scheme.{u}} (πX : X ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X) :
    ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).asIso.hom ⁻¹ᵁ U = U := by
  classical
  intro x
  haveI : Fintype G := Fintype.ofFinite G

  haveI : X.IsSeparated := by
    have : IsSeparated (πX ≫ Limits.terminal.from _) := inferInstance
    rw [Limits.terminal.comp_from] at this
    exact ⟨this⟩

  obtain ⟨U₀, hU₀, hmem⟩ := hAF (Finset.univ.image fun g : G => (ρ g).asIso.hom.base x)
  refine ⟨⨅ g : G, (ρ g).asIso.hom ⁻¹ᵁ U₀, ?_, ?_, ?_⟩
  · exact IsAffineOpen.iInf (fun g => hU₀.preimage_of_isIso (ρ g).asIso.hom)
  · rw [HADM10.mem_iInf_iff]
    intro g
    exact hmem _ (Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩)
  · intro h
    ext y
    constructor
    · intro hy
      change (ρ h).asIso.hom.base y ∈ (⨅ g : G, (ρ g).asIso.hom ⁻¹ᵁ U₀) at hy
      rw [HADM10.mem_iInf_iff] at hy
      rw [SetLike.mem_coe, HADM10.mem_iInf_iff]
      intro g

      have := hy (g * h⁻¹)
      change (ρ (g * h⁻¹)).asIso.hom.base ((ρ h).asIso.hom.base y) ∈ U₀ at this
      rw [← Scheme.Hom.comp_apply, show (ρ h).asIso.hom ≫ (ρ (g * h⁻¹)).asIso.hom = (ρ g).asIso.hom by
        rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]] at this
      exact this
    · intro hy
      rw [SetLike.mem_coe, HADM10.mem_iInf_iff] at hy
      change (ρ h).asIso.hom.base y ∈ (⨅ g : G, (ρ g).asIso.hom ⁻¹ᵁ U₀)
      rw [HADM10.mem_iInf_iff]
      intro g
      change ((ρ h).asIso.hom ≫ (ρ g).asIso.hom).base y ∈ U₀
      rw [show (ρ h).asIso.hom ≫ (ρ g).asIso.hom = (ρ (g * h)).asIso.hom by rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]]
      exact hy (g * h)
