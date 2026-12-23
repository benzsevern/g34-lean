/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_nonempty_phi_tensor_iso_phi_of_inPicZero.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationPicZero
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_nonempty_phi_tensor_iso_phi_of_inPicZero

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

public theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 M : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hM : InPicZero f L M) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty (
      (Scheme.Modules.pullback (L.translate x)).obj (𝓛 ⊗ M) ⊗ Scheme.Modules.dual (𝓛 ⊗ M) ≅
      (Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
  classical
  let Tx := L.translate x
  let X : A.Modules := (Scheme.Modules.pullback Tx).obj 𝓛
  let N : A.Modules := 𝓛 ⊗ M
  have hN : Scheme.Modules.IsInvertible N := Scheme.Modules.IsInvertible.tensor_monoidalV2 h𝓛 hM.1
  obtain ⟨U⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).2
  obtain ⟨W⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hN).2
  obtain ⟨E⟩ := hM.2 x

  let J : Scheme.Modules.dual 𝓛 ≅ M ⊗ Scheme.Modules.dual N :=
    (ρ_ (Scheme.Modules.dual 𝓛)).symm ≪≫ (Iso.refl _ ⊗ᵢ W.symm) ≪≫
      (α_ (Scheme.Modules.dual 𝓛) N (Scheme.Modules.dual N)).symm ≪≫
      ((α_ (Scheme.Modules.dual 𝓛) 𝓛 M).symm ⊗ᵢ Iso.refl _) ≪≫
      (((β_ (Scheme.Modules.dual 𝓛) 𝓛 ≪≫ U) ⊗ᵢ Iso.refl M) ⊗ᵢ Iso.refl _) ≪≫
      ((λ_ M) ⊗ᵢ Iso.refl _)
  exact ⟨(Scheme.Modules.pullbackTensorObjIso Tx 𝓛 M ⊗ᵢ Iso.refl _) ≪≫ ((Iso.refl X ⊗ᵢ E) ⊗ᵢ Iso.refl _) ≪≫
    (α_ X M (Scheme.Modules.dual N)) ≪≫ (Iso.refl X ⊗ᵢ J.symm)⟩
