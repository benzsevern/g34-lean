/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace AC1Aux

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

noncomputable def μIso (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) :=
  (α_ X₁ X₂ (Y₁ ⊗ Y₂)) ≪≫
    whiskerLeftIso X₁ ((α_ X₂ Y₁ Y₂).symm ≪≫ whiskerRightIso (β_ X₂ Y₁) Y₂ ≪≫ α_ Y₁ X₂ Y₂) ≪≫
      (α_ X₁ Y₁ (X₂ ⊗ Y₂)).symm

noncomputable def cancelIso {X D₁ D₂ N₁ N₂ : C} (h : X ⊗ (D₁ ⊗ D₂) ≅ 𝟙_ C) (e₁ : N₁ ⊗ D₁ ≅ 𝟙_ C) (e₂ : N₂ ⊗ D₂ ≅ 𝟙_ C) :
    X ≅ N₁ ⊗ N₂ :=

  (ρ_ X).symm ≪≫
    whiskerLeftIso X ((λ_ (𝟙_ C)).symm ≪≫ (tensorIso e₁ e₂).symm ≪≫ (μIso N₁ N₂ D₁ D₂).symm ≪≫ β_ (N₁ ⊗ N₂) (D₁ ⊗ D₂)) ≪≫
      (α_ X (D₁ ⊗ D₂) (N₁ ⊗ N₂)).symm ≪≫ whiskerRightIso h (N₁ ⊗ N₂) ≪≫ λ_ (N₁ ⊗ N₂)

end AC1Aux

open AC1Aux in
public theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hΛ : Nonempty (mumfordBundle f L M ≅ 𝟙_ ((pullback f f).Modules))) :
    Nonempty ((Scheme.Modules.pullback (addMor f L)).obj M ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M) := by
  classical
  obtain ⟨hΛ⟩ := hΛ

  obtain ⟨-, ⟨eM⟩⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  have eP : ∀ {B : Scheme.{u}} (g : B ⟶ A),
      Nonempty ((Scheme.Modules.pullback g).obj M ⊗ (Scheme.Modules.pullback g).obj (Scheme.Modules.dual M) ≅ 𝟙_ B.Modules) :=
    fun g => ⟨(Scheme.Modules.pullbackTensorObjIso g M (Scheme.Modules.dual M)).symm ≪≫
      (Scheme.Modules.pullback g).mapIso eM ≪≫ Scheme.Modules.pullbackTensorUnitObjIso g⟩
  obtain ⟨e₁⟩ := eP (pullback.fst f f)
  obtain ⟨e₂⟩ := eP (pullback.snd f f)

  have hΛ' : (Scheme.Modules.pullback (addMor f L)).obj M ⊗
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual M)) ≅ 𝟙_ _ := hΛ
  exact ⟨cancelIso hΛ' e₁ e₂⟩
