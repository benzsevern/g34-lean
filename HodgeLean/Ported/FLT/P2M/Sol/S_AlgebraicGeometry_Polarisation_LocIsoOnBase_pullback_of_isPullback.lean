/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_isPullback.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_isPullback

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u

public theorem solution
    {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    {M M' : A.Modules} (h : LocIsoOnBase f M M') :
    LocIsoOnBase f' ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj M') := by
  intro s'
  obtain ⟨U, hs, ⟨e⟩⟩ := h ((Spec.map (CommRingCat.ofHom φ)).base s')
  refine ⟨Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ U, hs, ⟨?_⟩⟩
  have hle : f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ U) ≤ g ⁻¹ᵁ (f ⁻¹ᵁ U) :=
    le_of_eq (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hg.w])
  have hρ := Scheme.Hom.resLE_comp_ι g hle
  exact (Scheme.Modules.pullbackComp _ g).app M ≪≫
    (Scheme.Modules.pullbackCongr hρ.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (g.resLE (f ⁻¹ᵁ U) _ hle) (f ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback (g.resLE (f ⁻¹ᵁ U) _ hle)).mapIso e ≪≫
    (Scheme.Modules.pullbackComp (g.resLE (f ⁻¹ᵁ U) _ hle) (f ⁻¹ᵁ U).ι).app M' ≪≫
    (Scheme.Modules.pullbackCongr hρ).app M' ≪≫
    ((Scheme.Modules.pullbackComp _ g).app M').symm
