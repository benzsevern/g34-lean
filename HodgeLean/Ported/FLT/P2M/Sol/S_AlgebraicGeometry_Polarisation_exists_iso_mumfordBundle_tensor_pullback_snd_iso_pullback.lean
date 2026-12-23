/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Definitions.Def_SheafOfModules_MonoidalV2
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationPicZero
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_isIso_lift_fst_addMor
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_exists_iso_mumfordBundle_tensor_pullback_snd_iso_pullback

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

public theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ σ : pullback f f ≅ pullback f f,
      σ.hom ≫ pullback.fst f f = pullback.fst f f ∧ σ.hom ≫ pullback.snd f f = addMor f L ∧
      Nonempty (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅
        (Scheme.Modules.pullback σ.hom).obj
          ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
            (Scheme.Modules.pullback (pullback.snd f f)).obj M)) := by
  haveI := Polarisation.isIso_lift_fst_addMor f L
  let σ : pullback f f ≅ pullback f f :=
    asIso (pullback.lift (pullback.fst f f) (addMor f L) (addMor_over f L).symm)
  have hσ1 : σ.hom ≫ pullback.fst f f = pullback.fst f f := pullback.lift_fst _ _ _
  have hσ2 : σ.hom ≫ pullback.snd f f = addMor f L := pullback.lift_snd _ _ _
  obtain ⟨-, ⟨εM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  refine ⟨σ, hσ1, hσ2, ⟨?_⟩⟩

  have e2 : (Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual M) ⊗
      (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackTensorObjIso (pullback.snd f f) (Scheme.Modules.dual M) M).symm ≪≫
      (Scheme.Modules.pullback (pullback.snd f f)).mapIso (β_ _ _ ≪≫ εM) ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso (pullback.snd f f)

  have c1 : (Scheme.Modules.pullback σ.hom).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) :=
    (Scheme.Modules.pullbackComp σ.hom (pullback.fst f f)).app _ ≪≫ (Scheme.Modules.pullbackCongr hσ1).app _
  have c2 : (Scheme.Modules.pullback σ.hom).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj M) ≅
      (Scheme.Modules.pullback (addMor f L)).obj M :=
    (Scheme.Modules.pullbackComp σ.hom (pullback.snd f f)).app _ ≪≫ (Scheme.Modules.pullbackCongr hσ2).app _

  have lhs : mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (addMor f L)).obj M :=
    α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ e2) ≪≫ ρ_ _)) ≪≫ β_ _ _

  have rhs : (Scheme.Modules.pullback σ.hom).obj
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (pullback.snd f f)).obj M) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (addMor f L)).obj M :=
    Scheme.Modules.pullbackTensorObjIso σ.hom _ _ ≪≫ (c1 ⊗ᵢ c2)
  exact lhs ≪≫ rhs.symm
