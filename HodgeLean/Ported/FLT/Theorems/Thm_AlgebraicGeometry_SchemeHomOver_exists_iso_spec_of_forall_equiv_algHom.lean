/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_SchemeHomOver_exists_iso_spec_of_forall_equiv_algHom.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_SchemeHomOver_exists_iso_spec_of_forall_equiv_algHom

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

theorem AlgebraicGeometry.SchemeHomOver.exists_iso_spec_of_forall_equiv_algHom
    {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) [IsAffine Y]
    (H : Type u) [CommRing H] [Algebra R H]
    (E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      (H →ₐ[R] T) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) y)
    (hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : H →ₐ[R] T),
      (E T' (a.comp φ)).1 = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (E T φ).1) :
    ∃ i : Spec (CommRingCat.of H) ≅ Y,
      i.hom ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : H →ₐ[R] T),
        (E T φ).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i.hom := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_SchemeHomOver_exists_iso_spec_of_forall_equiv_algHom.solution
