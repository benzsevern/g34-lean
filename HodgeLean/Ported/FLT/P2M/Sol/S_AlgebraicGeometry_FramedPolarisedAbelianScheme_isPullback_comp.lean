/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_isPullback_comp_and_comp_eq_map_of_isScalarTower
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackComp_hom_app_pullbackLocalSection
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

public theorem solution
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (h' : FramedPolarisedAbelianScheme.IsPullback ψ X' X'') :
    FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'' := by
  classical
  letI a1 : Algebra S S' := φ.toAlgebra
  letI a2 : Algebra S' S'' := ψ.toAlgebra
  letI a3 : Algebra S S'' := (ψ.comp φ).toAlgebra
  haveI : IsScalarTower S S' S'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨gA', hg', hhom', hP', ⟨pol'⟩, hι'⟩ := h
  obtain ⟨gA'', hg'', hhom'', hP'', ⟨pol''⟩, hι''⟩ := h'
  have hSpec : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hg : CategoryTheory.IsPullback (gA'' ≫ gA') X''.f X.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [hSpec]
    exact hg''.paste_horiz hg'
  refine ⟨gA'' ≫ gA', hg, ?_, ?_, ⟨?_⟩, ?_⟩
  ·
    intro T₀ t'' x y
    rw [← Category.assoc, hhom'' t'' x y, hhom' _ _ _]

    have hψ1 : 𝟙 T₀ ≫ ((t'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) =
        t'' ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
      rw [Category.id_comp, hSpec, Category.assoc]
    have key := fun (a b : SchemeHomOver ((t'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) X.f) =>
      congrArg Subtype.val (X.L.mul_natural _ _ (𝟙 T₀) hψ1 a b)
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at key
    rw [key]
    congr 2 <;> exact Subtype.ext (by simp [GoodReductionJacobian.schemeHomOverComp_coe])
  ·
    intro i
    rw [← Category.assoc, hP'' i, Category.assoc, hP' i, ← Category.assoc, ← hSpec]
  ·
    exact ((Scheme.Modules.pullbackComp gA'' gA').app X.pol).symm ≪≫ (Scheme.Modules.pullback gA'').mapIso pol' ≪≫ pol''
  ·
    have hpb1 : CategoryTheory.IsPullback gA' (X'.frame.toProj ≫ ProjSpace.π S' N) (X.frame.toProj ≫ ProjSpace.π S N)
        (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
      rw [X'.frame.toProj_π, X.frame.toProj_π]; exact hg'
    have hpb2 : CategoryTheory.IsPullback gA'' (X''.frame.toProj ≫ ProjSpace.π S'' N) (X'.frame.toProj ≫ ProjSpace.π S' N)
        (Spec.map (CommRingCat.ofHom (algebraMap S' S''))) := by
      rw [X''.frame.toProj_π, X'.frame.toProj_π]; exact hg''
    exact ((AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower S' S'' X.frame.toProj
      X'.frame.toProj X''.frame.toProj gA' gA'' hpb1 hι'.symm hpb2 hι''.symm).2).symm
