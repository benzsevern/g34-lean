/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_OModulePresheaf_subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_OModulePresheaf_subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace P2mVan

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

theorem isEmpty_idx {i : ℕ} (h : Fintype.card K.ι ≤ i) : IsEmpty (K.Idx i) := by
  refine ⟨fun s => ?_⟩
  have := Fintype.card_le_of_injective s.1 s.2.injective
  rw [Fintype.card_fin] at this
  omega

theorem subsingleton_cochain {i : ℕ} (h : Fintype.card K.ι ≤ i) : Subsingleton (F.cochain K i) := by
  haveI := isEmpty_idx K h
  infer_instance

theorem subsingleton_H0 (h : Fintype.card K.ι = 0) : Subsingleton (F.H0 K) := by
  haveI := subsingleton_cochain F K h.le
  infer_instance

theorem subsingleton_HSucc {i : ℕ} (h : Fintype.card K.ι ≤ i + 1) : Subsingleton (F.HSucc K i) := by
  haveI := subsingleton_cochain F K h
  infer_instance

theorem cechFinrank_eq_zero [Nontrivial R] {i : ℕ} (h : Fintype.card K.ι ≤ i) : F.cechFinrank K i = 0 := by
  cases i with
  | zero =>
    haveI := subsingleton_H0 F K (Nat.le_zero.mp h)
    exact Module.finrank_zero_of_subsingleton
  | succ j =>
    haveI := subsingleton_HSucc F K h
    exact Module.finrank_zero_of_subsingleton

theorem eulerChar_eq_sum_range [Nontrivial R] {N : ℕ} (h : Fintype.card K.ι ≤ N) :
    F.eulerChar K = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (F.cechFinrank K i : ℤ) := by
  rw [OModulePresheaf.eulerChar_def]
  refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [cechFinrank_eq_zero F K hi, Nat.cast_zero, mul_zero]

theorem main :
    (∀ i : ℕ, Fintype.card K.ι ≤ i → IsEmpty (K.Idx i)) ∧
    (∀ i : ℕ, Fintype.card K.ι ≤ i → Subsingleton (F.cochain K i)) ∧
    (∀ i : ℕ, Fintype.card K.ι ≤ i + 1 → Subsingleton (F.HSucc K i)) ∧
    (Nontrivial R →
      (∀ i : ℕ, Fintype.card K.ι ≤ i → F.cechFinrank K i = 0) ∧
      (∀ N : ℕ, Fintype.card K.ι ≤ N →
        F.eulerChar K = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (F.cechFinrank K i : ℤ))) :=
  ⟨fun _ h => isEmpty_idx K h, fun _ h => subsingleton_cochain F K h, fun _ h => subsingleton_HSucc F K h,
    fun _ => ⟨fun _ h => cechFinrank_eq_zero F K h, fun _ h => eulerChar_eq_sum_range F K h⟩⟩

end P2mVan

public theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) :
    (∀ i : ℕ, Fintype.card K.ι ≤ i → IsEmpty (K.Idx i)) ∧
    (∀ i : ℕ, Fintype.card K.ι ≤ i → Subsingleton (F.cochain K i)) ∧
    (∀ i : ℕ, Fintype.card K.ι ≤ i + 1 → Subsingleton (F.HSucc K i)) ∧
    (Nontrivial R →
      (∀ i : ℕ, Fintype.card K.ι ≤ i → F.cechFinrank K i = 0) ∧
      (∀ N : ℕ, Fintype.card K.ι ≤ N →
        F.eulerChar K = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (F.cechFinrank K i : ℤ))) :=
  P2mVan.main F K
