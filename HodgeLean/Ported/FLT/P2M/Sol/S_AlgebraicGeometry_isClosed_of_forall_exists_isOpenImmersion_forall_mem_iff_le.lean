/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le.lean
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

namespace P2MW.S_AlgebraicGeometry_isClosed_of_forall_exists_isOpenImmersion_forall_mem_iff_le

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

public theorem solution
    {E : Scheme.{u}} (T : Set E)
    (h : ∀ e : E, ∃ (S : Type u) (_ : CommRing S) (ι : Spec (CommRingCat.of S) ⟶ E) (_ : IsOpenImmersion ι)
        (I : Ideal S), e ∈ Set.range ι.base ∧ ∀ 𝔮 : PrimeSpectrum S, ι.base 𝔮 ∈ T ↔ I ≤ 𝔮.asIdeal) :
    IsClosed T := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨S, _, ι, _, I, ⟨𝔮ₓ, rfl⟩, hiff⟩ := h x
  refine ⟨ι.base '' (PrimeSpectrum.zeroLocus (I : Set S))ᶜ, ?_, ?_, ?_⟩
  · rintro _ ⟨𝔮, h𝔮, rfl⟩ hT
    exact h𝔮 ((PrimeSpectrum.mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr ((hiff 𝔮).mp hT)))
  · exact ι.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  · exact ⟨𝔮ₓ, fun hz => hx ((hiff 𝔮ₓ).mpr (SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hz))), rfl⟩
