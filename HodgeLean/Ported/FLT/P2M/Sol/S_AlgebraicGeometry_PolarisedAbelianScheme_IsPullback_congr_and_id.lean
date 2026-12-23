/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_congr_and_id.lean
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

namespace P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_congr_and_id

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace BenchR_EDb

universe u

theorem specMap_ofHom_id (S : Type u) [CommRing S] :
    Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 (Spec (CommRingCat.of S)) := by
  rw [CommRingCat.ofHom_id]; exact Spec.map_id _

end BenchR_EDb

open BenchR_EDb in
public theorem solution
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] :
    (∀ (φ ψ : S →+* S') (u : PolarisedAbelianScheme g d n S) (v : PolarisedAbelianScheme g d n S'),
      φ = ψ → PolarisedAbelianScheme.IsPullback φ u v → PolarisedAbelianScheme.IsPullback ψ u v) ∧
    (∀ u : PolarisedAbelianScheme g d n S, PolarisedAbelianScheme.IsPullback (RingHom.id S) u u) := by
  refine ⟨?_, ?_⟩
  · rintro φ ψ u v rfl h
    exact h
  · intro u
    have e : Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 (Spec (CommRingCat.of S)) :=
      specMap_ofHom_id S
    haveI : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by rw [e]; infer_instance
    have hg : CategoryTheory.IsPullback (𝟙 u.A) u.f u.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) :=
      CategoryTheory.IsPullback.of_horiz_isIso ⟨by rw [e]; simp⟩
    refine ⟨𝟙 u.A, hg, ?_, ?_, ?_⟩
    · intro T t' x y
      have hψ : 𝟙 T ≫ t' = t' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by rw [e]; simp
      have key := u.L.mul_natural t' (t' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S))) (𝟙 T) hψ x y
      have hx : schemeHomOverComp (𝟙 T) hψ x =
          ⟨x.1 ≫ 𝟙 u.A, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩ :=
        Subtype.ext (by simp [schemeHomOverComp])
      have hy : schemeHomOverComp (𝟙 T) hψ y =
          ⟨y.1 ≫ 𝟙 u.A, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩ :=
        Subtype.ext (by simp [schemeHomOverComp])
      rw [← hx, ← hy, ← key]
      simp [schemeHomOverComp]
    · intro i
      rw [e]; simp
    · exact ⟨(Scheme.Modules.pullbackId u.A).app u.pol⟩
