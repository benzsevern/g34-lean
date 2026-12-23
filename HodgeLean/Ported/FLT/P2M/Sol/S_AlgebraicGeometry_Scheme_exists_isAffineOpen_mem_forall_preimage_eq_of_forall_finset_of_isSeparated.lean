/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

public theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).asIso.hom ⁻¹ᵁ U = U := by
  classical
  haveI : Fintype G := Fintype.ofFinite G

  have mem_finset_inf : ∀ {ι : Type v} (V : ι → X.Opens) (s : Finset ι) (y : X),
      y ∈ s.inf V ↔ ∀ i ∈ s, y ∈ V i := by
    intro ι V s y
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.inf_cons, Opens.mem_inf, ih, Finset.forall_mem_cons]

  have aff_finset_inf : ∀ {ι : Type v} (V : ι → X.Opens) (_ : ∀ i, IsAffineOpen (V i)) (s : Finset ι),
      s.Nonempty → IsAffineOpen (s.inf V) := by
    intro ι V hV s
    induction s using Finset.cons_induction with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | cons a s ha ih =>
      intro _
      rw [Finset.inf_cons]
      by_cases hs : s.Nonempty
      · exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (hV a) (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.inf_empty, inf_top_eq]; exact hV a

  obtain ⟨U₀, hU₀, hxU₀⟩ := hAF (Finset.univ.image fun g : G => (ρ g).asIso.hom.base x)
  let V : G → X.Opens := fun g => (ρ g).asIso.hom ⁻¹ᵁ U₀
  have hV : ∀ g, IsAffineOpen (V g) := fun g => hU₀.preimage_of_isIso (ρ g).asIso.hom
  refine ⟨Finset.univ.inf V, aff_finset_inf V hV _ ⟨1, Finset.mem_univ _⟩, ?_, ?_⟩
  · rw [mem_finset_inf]
    intro g _
    show (ρ g).asIso.hom.base x ∈ U₀
    exact hxU₀ _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
  · intro h
    ext y
    constructor
    · intro hy

      have hy' : (ρ h).asIso.hom.base y ∈ Finset.univ.inf V := hy
      rw [SetLike.mem_coe, mem_finset_inf]
      intro g _
      have := (mem_finset_inf V _ _).mp hy' (g * h⁻¹) (Finset.mem_univ _)

      show (ρ g).asIso.hom.base y ∈ U₀
      have e : (ρ h).asIso.hom ≫ (ρ (g * h⁻¹)).asIso.hom = (ρ g).asIso.hom := by
        rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      rw [← e, Scheme.Hom.comp_base, TopCat.comp_app]
      exact this
    · intro hy
      have hy' : y ∈ Finset.univ.inf V := hy
      show (ρ h).asIso.hom.base y ∈ Finset.univ.inf V
      rw [mem_finset_inf]
      intro g _
      have := (mem_finset_inf V _ _).mp hy' (g * h) (Finset.mem_univ _)
      show (ρ g).asIso.hom.base ((ρ h).asIso.hom.base y) ∈ U₀
      have e : (ρ h).asIso.hom ≫ (ρ g).asIso.hom = (ρ (g * h)).asIso.hom := by
        rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]
      rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, e]
      exact this
