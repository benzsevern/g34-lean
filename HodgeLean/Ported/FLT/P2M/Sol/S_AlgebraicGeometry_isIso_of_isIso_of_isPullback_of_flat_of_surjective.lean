/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective.lean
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

namespace P2MW.S_AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public theorem solution
    {S S' A B A' B' : Scheme.{0}} (b : S' ⟶ S) [Flat b] [Surjective b] [QuasiCompact b]
    (pA : A ⟶ S) (pB : B ⟶ S) (φ : A ⟶ B) (hφ : φ ≫ pB = pA)
    (pA' : A' ⟶ S') (pB' : B' ⟶ S') (φ' : A' ⟶ B') (hφ' : φ' ≫ pB' = pA')
    (gA : A' ⟶ A) (gB : B' ⟶ B) (sqA : IsPullback gA pA' pA b) (sqB : IsPullback gB pB' pB b)
    (comm : φ' ≫ gB = gA ≫ φ) (hiso : IsIso φ') :
    IsIso φ := by

  have outer : IsPullback (φ' ≫ pB') gA b (φ ≫ pB) := by
    rw [hφ', hφ]
    exact sqA.flip
  have sq : IsPullback φ' gA gB φ := IsPullback.of_right outer comm sqB.flip

  have hS : Surjective gB := MorphismProperty.of_isPullback sqB.flip inferInstance
  have hF : Flat gB := MorphismProperty.of_isPullback sqB.flip inferInstance
  have hQ : QuasiCompact gB := MorphismProperty.of_isPullback sqB.flip inferInstance
  have hQ' : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) gB := ⟨⟨hS, hF⟩, hQ⟩
  have hP : (MorphismProperty.isomorphisms Scheme.{0}) φ' := (MorphismProperty.isomorphisms.iff _).mpr hiso
  exact (MorphismProperty.isomorphisms.iff _).mp
    (MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{0})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq hQ' hP)
