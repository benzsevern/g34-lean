/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Polarisation

universe u

public theorem solution
    {S S' : Type u} [CommRing S] [CommRing S'] {X Y : Scheme.{u}}
    {g : X ⟶ Spec (CommRingCat.of S)} (g' : Y ⟶ Spec (CommRingCat.of S')) (h : Y ⟶ X)
    (φ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (comm : h ≫ g = g' ≫ φ)
    {M M' : X.Modules} (hM : LocIsoOnBase g M M') :
    LocIsoOnBase g' ((Scheme.Modules.pullback h).obj M) ((Scheme.Modules.pullback h).obj M') := by
  intro s'
  obtain ⟨U, hs, ⟨e⟩⟩ := hM (φ.base s')
  refine ⟨φ ⁻¹ᵁ U, hs, ⟨?_⟩⟩

  have hle : g' ⁻¹ᵁ (φ ⁻¹ᵁ U) ≤ h ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, comm]
  let r : (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).toScheme ⟶ (g ⁻¹ᵁ U).toScheme := h.resLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)) hle
  have hr : r ≫ (g ⁻¹ᵁ U).ι = (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).ι ≫ h := Scheme.Hom.resLE_comp_ι _ _
  exact ((Scheme.Modules.pullbackComp (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).ι h).app M) ≪≫
    (Scheme.Modules.pullbackCongr hr.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp r (g ⁻¹ᵁ U).ι).app M).symm ≪≫
        (Scheme.Modules.pullback r).mapIso e ≪≫
          (Scheme.Modules.pullbackComp r (g ⁻¹ᵁ U).ι).app M' ≪≫
            (Scheme.Modules.pullbackCongr hr).app M' ≪≫
              ((Scheme.Modules.pullbackComp (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).ι h).app M').symm
