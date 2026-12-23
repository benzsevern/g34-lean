/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_quasiCompact_and_isSeparated_of_isPullback_of_faithfullyFlat.lean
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

namespace P2MW.S_AlgebraicGeometry_quasiCompact_and_isSeparated_of_isPullback_of_faithfullyFlat

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

public theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    [QuasiCompact f'] [IsSeparated f'] :
    QuasiCompact f ∧ IsSeparated f := by

  have hff : (CommRingCat.ofHom (algebraMap S S')).hom.FaithfullyFlat := by
    rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]; infer_instance
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap S S'))).mpr hff
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap S S'))) :=
    ⟨⟨hsurj, hflat⟩, inferInstance⟩
  refine ⟨?_, ?_⟩
  ·
    haveI : Surjective c := MorphismProperty.of_isPullback (P := @Surjective) hc.flip hsurj
    haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
    have hs : Function.Surjective c.base := c.surjective
    haveI : CompactSpace X := ⟨by rw [← hs.range_eq]; exact isCompact_range c.continuous⟩
    exact (quasiCompact_iff_compactSpace f).mpr inferInstance
  ·
    have hP : (MorphismProperty.diagonal @UniversallyClosed : MorphismProperty Scheme.{u}) f' := by
      show UniversallyClosed (pullback.diagonal f')
      infer_instance
    haveI hU : UniversallyClosed (pullback.diagonal f) :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.diagonal @UniversallyClosed)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hc.flip hQ hP
    exact ⟨IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal f).isClosedMap.isClosed_range⟩
