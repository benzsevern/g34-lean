/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_exists_ideal_forall_exists_comp_eq_specMap_comp_iff_le_ker_of_isClosedImmersion.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_IsClosedImmersion_exists_ideal_forall_exists_comp_eq_specMap_iff_forall_map_eq_zero
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_exists_ideal_forall_exists_comp_eq_specMap_comp_iff_le_ker_of_isClosedImmersion

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public theorem solution
    {R : Type u} [CommRing R] {X Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι]
    (y : Spec (CommRingCat.of R) ⟶ X) :
    ∃ J : Ideal R, ∀ (R' : Type u) [CommRing R'] (ψ : R →+* R'),
      (∃ z : Spec (CommRingCat.of R') ⟶ Z, z ≫ ι = Spec.map (CommRingCat.ofHom ψ) ≫ y) ↔ J ≤ RingHom.ker ψ := by
  haveI : IsClosedImmersion (pullback.snd ι y) := inferInstance
  obtain ⟨J, hJ⟩ := AlgebraicGeometry.IsClosedImmersion.exists_ideal_forall_exists_comp_eq_specMap_iff_forall_map_eq_zero
    (pullback.snd ι y)
  refine ⟨J, fun R' _ ψ => ?_⟩
  constructor
  · rintro ⟨z, hz⟩
    have h1 : ∀ x ∈ J, ψ x = 0 :=
      (hJ R' ψ).mp ⟨pullback.lift z (Spec.map (CommRingCat.ofHom ψ)) hz, pullback.lift_snd _ _ _⟩
    exact fun x hx => (RingHom.mem_ker).mpr (h1 x hx)
  · intro hle
    obtain ⟨t, ht⟩ := (hJ R' ψ).mpr (fun x hx => (RingHom.mem_ker).mp (hle hx))
    exact ⟨t ≫ pullback.fst ι y, by rw [Category.assoc, pullback.condition, ← Category.assoc, ht]⟩
