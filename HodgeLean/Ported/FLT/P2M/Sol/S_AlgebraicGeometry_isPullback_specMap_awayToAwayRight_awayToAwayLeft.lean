/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_isPullback_specMap_awayToAwayRight_awayToAwayLeft.lean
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

namespace P2MW.S_AlgebraicGeometry_isPullback_specMap_awayToAwayRight_awayToAwayLeft

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

public theorem solution
    {R : Type u} [CommRing R] (f g : R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight f g :
        Localization.Away f →+* Localization.Away (f * g))))
      (Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft g f :
        Localization.Away g →+* Localization.Away (f * g))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))) := by
  classical

  let Rg := Localization.Away g
  let T' := Localization.Away (algebraMap R Rg f)

  haveI hT' : IsLocalization.Away (f * g) T' := inferInstance

  let fm : Localization.Away f →+* T' :=
    IsLocalization.Away.lift f (g := algebraMap R T')
      (by
        have : IsUnit (algebraMap Rg T' (algebraMap R Rg f)) := IsLocalization.Away.algebraMap_isUnit _
        rwa [← IsScalarTower.algebraMap_apply] at this)
  have hfm : fm.comp (algebraMap R (Localization.Away f)) = (algebraMap Rg T').comp (algebraMap R Rg) := by
    rw [IsLocalization.Away.lift_comp]; exact (IsScalarTower.algebraMap_eq R Rg T')

  haveI : IsLocalization ((Submonoid.powers f).map (algebraMap R Rg)) T' := by
    rw [Submonoid.map_powers]; exact inferInstance
  have hpo := CommRingCat.isPushout_of_isLocalization (algebraMap R Rg) fm hfm (Submonoid.powers f)

  have hpb := (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip

  let e : Localization.Away (f * g) ≃ₐ[R] T' :=
    IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization.Away (f * g)) T'
  have h₁ : (IsLocalization.Away.awayToAwayRight f g : Localization.Away f →+* Localization.Away (f * g)) =
      e.symm.toAlgHom.toRingHom.comp fm := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext x
    simp only [RingHom.coe_comp, Function.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
    rw [show fm (algebraMap R _ x) = algebraMap R T' x from IsLocalization.Away.lift_eq _ _ _]
    exact (e.symm.commutes x).symm
  have h₂ : (IsLocalization.Away.awayToAwayLeft g f : Localization.Away g →+* Localization.Away (f * g)) =
      e.symm.toAlgHom.toRingHom.comp (algebraMap Rg T') := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext x
    simp only [RingHom.coe_comp, Function.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    rw [← IsScalarTower.algebraMap_apply]
    exact (e.symm.commutes x).symm

  let ιIso : Spec (CommRingCat.of (Localization.Away (f * g))) ≅ Spec (CommRingCat.of T') :=
    Scheme.Spec.mapIso (e.symm.toRingEquiv.toCommRingCatIso).op
  have hι : ιIso.hom = Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) := rfl
  rw [h₁, h₂, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, ← hι]
  refine hpb.of_iso ιIso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp
  · simp
