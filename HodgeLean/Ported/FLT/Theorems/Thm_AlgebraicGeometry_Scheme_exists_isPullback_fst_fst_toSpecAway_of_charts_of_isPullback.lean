/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (i j l : Fin k) :
    ∃ (τ : B i →ₐ[S] Localization.Away (r i * r j * r l))
      (fT : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
        Spec (CommRingCat.of (Localization.Away (r i * r j * r l)))),
      (letI := τ.toRingHom.toAlgebra
       IsLocalization.Away (algebraMap S (B i) (r j * r l)) (Localization.Away (r i * r j * r l))) ∧
      CategoryTheory.IsPullback
        (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫ Limits.pullback.fst (ι i) (ι j))
        fT (f' i) (Spec.map (CommRingCat.ofHom τ.toRingHom)) ∧
      fT ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j * r l)))) =
        (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫
          Limits.pullback.fst (ι i) (ι j)) ≫ ι i ≫ f := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback.solution
