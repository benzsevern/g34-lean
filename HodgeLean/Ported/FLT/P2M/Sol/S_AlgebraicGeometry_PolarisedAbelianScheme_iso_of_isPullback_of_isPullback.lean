/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_isPullback_of_isPullback.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_isPullback_of_isPullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

public theorem solution
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (v v' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u v) (h' : PolarisedAbelianScheme.IsPullback φ u v') :
    PolarisedAbelianScheme.Iso v v' := by
  obtain ⟨gA, hg, hmul, hP, ⟨epol⟩⟩ := h
  obtain ⟨gA', hg', hmul', hP', ⟨epol'⟩⟩ := h'

  let e : v.A ≅ v'.A := hg.isoIsPullback _ _ hg'
  have he₁ : e.hom ≫ gA' = gA := hg.isoIsPullback_hom_fst _ _ hg'
  have he₂ : e.hom ≫ v'.f = v.f := hg.isoIsPullback_hom_snd _ _ hg'
  refine ⟨e, he₂, ?_, ?_, ?_⟩
  ·
    intro T t x y
    apply hg'.hom_ext
    · rw [Category.assoc, he₁, hmul t x y, hmul']
      congr 2 <;> exact Subtype.ext (by simp only [Category.assoc, he₁])
    · rw [Category.assoc, he₂, (v.L.mul t x y).2]
      exact ((v'.L.mul t _ _).2).symm
  ·
    intro i
    apply hg'.hom_ext
    · rw [Category.assoc, he₁, hP i, hP' i]
    · rw [Category.assoc, he₂, (v.P i).2, (v'.P i).2]
  ·
    intro s
    refine ⟨⊤, TopologicalSpace.Opens.mem_top s, ?_⟩
    have E : (Scheme.Modules.pullback e.hom).obj v'.pol ≅ v.pol :=
      (Scheme.Modules.pullback e.hom).mapIso epol'.symm ≪≫ (Scheme.Modules.pullbackComp e.hom gA').app u.pol ≪≫
        (Scheme.Modules.pullbackCongr he₁).app u.pol ≪≫ epol
    exact ⟨(Scheme.Modules.pullback (v.f ⁻¹ᵁ ⊤).ι).mapIso E⟩
