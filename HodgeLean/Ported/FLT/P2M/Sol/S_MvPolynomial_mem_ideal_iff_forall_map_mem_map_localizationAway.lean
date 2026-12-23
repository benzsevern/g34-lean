/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_MvPolynomial_mem_ideal_iff_forall_map_mem_map_localizationAway.lean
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

namespace P2MW.S_MvPolynomial_mem_ideal_iff_forall_map_mem_map_localizationAway

set_option autoImplicit false
open MvPolynomial

namespace P3LocalMem

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem exists_pow_C_mul_mem {σ : Type} {A : Type} [CommRing A] (a : A)
    (I : Ideal (MvPolynomial σ A)) (f : MvPolynomial σ A)
    (h : MvPolynomial.map (algebraMap A (Localization.Away a)) f ∈
        Ideal.map (MvPolynomial.map (algebraMap A (Localization.Away a))) I) :
    ∃ n : ℕ, (C a : MvPolynomial σ A) ^ n * f ∈ I := by
  set M : Submonoid (MvPolynomial σ A) := (Submonoid.powers a).map (C (σ := σ)) with hM
  haveI : IsLocalization M (MvPolynomial σ (Localization.Away a)) :=
    MvPolynomial.isLocalization (Submonoid.powers a) (Localization.Away a)
  rw [← MvPolynomial.algebraMap_def] at h
  obtain ⟨⟨⟨g, hg⟩, ⟨s, hs⟩⟩, hgs⟩ := (IsLocalization.mem_map_algebraMap_iff M _).mp h
  simp only at hgs
  rw [← map_mul] at hgs
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists M _).mp hgs
  simp only at hc'
  obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_map.mp hc
  refine ⟨k + m, ?_⟩
  have : (C a : MvPolynomial σ A) ^ (k + m) * f = C (a ^ k) * (f * C (a ^ m)) := by
    rw [pow_add, map_pow, map_pow]; ring
  rw [this, hc']
  exact I.mul_mem_left _ hg

end P3LocalMem

public theorem solution
    {σ : Type} (A : Type) [CommRing A] {ι : Type} (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (I : Ideal (MvPolynomial σ A)) (f : MvPolynomial σ A) :
    f ∈ I ↔ ∀ i : ι,
      MvPolynomial.map (algebraMap A (Localization.Away (r i))) f ∈
        Ideal.map (MvPolynomial.map (algebraMap A (Localization.Away (r i)))) I := by
  constructor
  · intro hf i
    exact Ideal.mem_map_of_mem _ hf
  · intro H
    have hs : Ideal.span ((C : A →+* MvPolynomial σ A) '' Set.range r) = ⊤ := by
      rw [← Ideal.map_span, hr, Ideal.map_top]
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem I _ hs f
    rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩⟩
    obtain ⟨n, hn⟩ := P3LocalMem.exists_pow_C_mul_mem (r i) I f (H i)
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
