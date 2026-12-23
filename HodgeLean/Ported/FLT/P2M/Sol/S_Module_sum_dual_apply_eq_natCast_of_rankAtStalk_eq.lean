/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Theorems.Thm_IsBaseChange_exists_dual_comp_eq_algebraMap_and_sum_smul_eq
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq

set_option autoImplicit false

universe u v

open scoped BigOperators

namespace Ws23TR

section DualFamily

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A))

def combo : (Fin n → A) →ₗ[A] M := ∑ i, (LinearMap.proj i).smulRight (x i)

theorem combo_apply (c : Fin n → A) : combo x c = ∑ i, c i • x i := by
  simp [combo, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem combo_pi (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) (m : M) : combo x (LinearMap.pi φ m) = m := by
  rw [combo_apply]
  simpa only [LinearMap.pi_apply] using hxφ m

theorem finite_of_dualFamily (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) : Module.Finite A M :=
  Module.Finite.of_surjective (combo x) fun m => ⟨LinearMap.pi φ m, combo_pi x φ hxφ m⟩

theorem projective_of_dualFamily (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) : Module.Projective A M :=
  Module.Projective.of_split (LinearMap.pi φ) (combo x) (LinearMap.ext fun m => combo_pi x φ hxφ m)

theorem sum_dual_apply_eq_finrank [Module.Free A M] [Module.Finite A M]
    (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) :
    ∑ i, φ i (x i) = (Module.finrank A M : A) := by
  have hid : (LinearMap.id : M →ₗ[A] M) = ∑ i, (φ i).smulRight (x i) := by
    ext m
    simp only [LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply]
    exact (hxφ m).symm
  have h := LinearMap.trace_id A M
  rw [hid, map_sum] at h
  simpa only [LinearMap.trace_smulRight] using h

end DualFamily

end Ws23TR

public theorem solution
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    (d : ℕ) (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = d) :
    ∑ i, φ i (x i) = (d : A) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_localization
  intro J hJ
  rw [map_sub, map_natCast, sub_eq_zero, map_sum]
  have hbc : IsBaseChange (Localization.AtPrime J) (LocalizedModule.mkLinearMap J.primeCompl M) :=
    IsLocalizedModule.isBaseChange J.primeCompl (Localization.AtPrime J) (LocalizedModule.mkLinearMap J.primeCompl M)
  obtain ⟨φ', h1, h2⟩ :=
    IsBaseChange.exists_dual_comp_eq_algebraMap_and_sum_smul_eq
      (LocalizedModule.mkLinearMap J.primeCompl M) hbc x φ hxφ
  haveI : Module.Finite (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    Ws23TR.finite_of_dualFamily _ φ' h2
  haveI : Module.Projective (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    Ws23TR.projective_of_dualFamily _ φ' h2
  haveI : Module.Free (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank (Localization.AtPrime J) (LocalizedModule J.primeCompl M) = d := by
    have := hd ⟨J, hJ.isPrime⟩
    rwa [Module.rankAtStalk] at this
  calc ∑ i, algebraMap A (Localization.AtPrime J) (φ i (x i))
      = ∑ i, φ' i (LocalizedModule.mkLinearMap J.primeCompl M (x i)) := by simp_rw [h1]
    _ = (Module.finrank (Localization.AtPrime J) (LocalizedModule J.primeCompl M) : Localization.AtPrime J) :=
        Ws23TR.sum_dual_apply_eq_finrank _ φ' h2
    _ = (d : Localization.AtPrime J) := by rw [hrank]
