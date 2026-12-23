/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_iso_of_isReframe.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaReframe
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaLevelGroup
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_iso_forall_app_eq_of_toProj_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_toProj_eq_of_forall_sections_eq_univ
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_iso_of_isReframe
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

open Opposite

universe u

namespace PPofIso

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {M M' : X.Modules} {N : ℕ}

theorem app_map (φ : M ⟶ M') {V V' : X.Opens} (hle : V' ≤ V) (x : Γ(M, V)) :
    M'.presheaf.map (homOfLE hle).op (φ.app V x) = φ.app V' (M.presheaf.map (homOfLE hle).op x) := by
  have := φ.mapPresheaf.naturality (homOfLE hle).op
  have e := congrArg (fun f => f x) this
  simpa using e.symm

theorem app_bijective (φ : M ≅ M') (V : X.Opens) : Function.Bijective (φ.hom.app V) := by
  have h1 : ∀ x, φ.inv.app V (φ.hom.app V x) = x := fun x => by
    have e := congrArg (fun g : M ⟶ M => g.app V x) φ.hom_inv_id
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at e
    exact e
  have h2 : ∀ y, φ.hom.app V (φ.inv.app V y) = y := fun y => by
    have e := congrArg (fun g : M' ⟶ M' => g.app V y) φ.inv_hom_id
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at e
    exact e
  exact ⟨fun a b hab => by rw [← h1 a, ← h1 b, hab], fun y => ⟨_, h2 y⟩⟩

noncomputable def ofIso (𝔓 : Scheme.Modules.ProjPresentation M f N) (φ : M ≅ M') :
    Scheme.Modules.ProjPresentation M' f N where
  σ i := φ.hom.app ⊤ (𝔓.σ i)
  toProj := 𝔓.toProj
  toProj_π := 𝔓.toProj_π
  frame i V hV := by
    have key : (fun g : Γ(X, V) => g • (M'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (φ.hom.app ⊤ (𝔓.σ i)) : Γ(M', V))) =
        (φ.hom.app V) ∘ (fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (𝔓.σ i) : Γ(M, V))) := by
      funext g
      simp only [Function.comp_apply, app_map, Scheme.Modules.Hom.app_smul]
    rw [key]
    exact (app_bijective φ V).comp (𝔓.frame i V hV)
  app_ratio_smul i j := by
    rw [app_map, app_map, ← Scheme.Modules.Hom.app_smul, 𝔓.app_ratio_smul i j]

theorem exists_of_iso (𝔓 : Scheme.Modules.ProjPresentation M f N) (φ : M ≅ M') :
    ∃ 𝔔 : Scheme.Modules.ProjPresentation M' f N, (∀ i, 𝔔.σ i = φ.hom.app ⊤ (𝔓.σ i)) ∧ 𝔔.toProj = 𝔓.toProj :=
  ⟨ofIso 𝔓 φ, fun _ => rfl, rfl⟩

end PPofIso

namespace CL4Sol

theorem key {S : Type u} [CommRing S] {A : Scheme.{u}} {f g : A ⟶ Spec (CommRingCat.of S)} (hfg : g = f)
    {L L' : A.Modules} {N : ℕ}
    (PX P' : Scheme.Modules.ProjPresentation L f N) (coef : Fin (N + 1) → Fin (N + 1) → Γ(A, ⊤))
    (hP' : ∀ i, P'.σ i = ∑ j, coef i j • PX.σ j)
    (Y1 Q1 : Scheme.Modules.ProjPresentation L' g N) (hQ1 : ∀ i, Q1.σ i = ∑ j, coef i j • Y1.σ j)
    (hι : Y1.toProj = PX.toProj) : Q1.toProj = P'.toProj := by
  subst hfg
  obtain ⟨ψ, hψ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_iso_forall_app_eq_of_toProj_eq Y1 PX hι
  obtain ⟨Q2, hQ2σ, hQ2π⟩ := PPofIso.exists_of_iso Q1 ψ
  have hσ : ∀ i, Q2.σ i = P'.σ i := fun i => by
    rw [hQ2σ, hQ1 i, hP' i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.Modules.Hom.app_smul, hψ]
  rw [← hQ2π]
  exact AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_of_forall_sections_eq_univ Q2 P' hσ

theorem main
    {g N n : ℕ} {S : Type} [CommRing S] (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (X Y X' Y' : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X Y) (hX : X.IsReframe U X') (hY : Y.IsReframe U Y') :
    FramedPolarisedAbelianScheme.Iso X' Y' := by
  classical
  obtain ⟨e, he, hι, hmul, hP, hpol⟩ := h
  obtain ⟨P', h1, h2, rfl, hP'⟩ := hX
  obtain ⟨Q', k1, k2, rfl, hQ'⟩ := hY
  obtain ⟨Y1, hY1σ, hY1π⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq e.hom Y.frame
  obtain ⟨Q1, hQ1σ, hQ1π⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq e.hom Q'

  have hc : ∀ r : S, (e.hom.app ⊤).hom ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom r)) =
      (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom r) := by
    intro r
    have e1 : Y.f.app ⊤ ≫ e.hom.app ⊤ = X.f.app ⊤ := by
      rw [← he, Scheme.Hom.comp_app]; rfl
    rw [show Y.f.appLE ⊤ ⊤ le_top = Y.f.app ⊤ from (Scheme.Hom.app_eq_appLE Y.f).symm,
      show X.f.appLE ⊤ ⊤ le_top = X.f.app ⊤ from (Scheme.Hom.app_eq_appLE X.f).symm, ← e1]
    rfl

  have hcoef : ∀ i, Q1.σ i = ∑ j, ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (U i j))) • Y1.σ j := by
    intro i
    have hsum : ∀ (F : Fin (N + 1) → Γ(Y.pol, ⊤)),
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app Y.pol) ⊤) (∑ j, F j) =
          ∑ j, (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app Y.pol) ⊤) (F j) :=
      fun F => map_sum (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app Y.pol) ⊤).hom F _
    rw [hQ1σ i, hQ' i]
    refine (hsum _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
    rw [hY1σ j, ← hc]
    rfl
  have hkey := key he X.frame P' (fun i j => (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (U i j)))
    hP' Y1 Q1 hcoef (by rw [hY1π, hι])
  refine ⟨e, he, ?_, hmul, hP, hpol⟩
  show e.hom ≫ Q'.toProj = P'.toProj
  rw [← hQ1π]
  exact hkey

end CL4Sol

public theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (X Y X' Y' : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X Y) (hX : X.IsReframe U X') (hY : Y.IsReframe U Y') :
    FramedPolarisedAbelianScheme.Iso X' Y' :=
  CL4Sol.main U X Y X' Y' h hX hY
