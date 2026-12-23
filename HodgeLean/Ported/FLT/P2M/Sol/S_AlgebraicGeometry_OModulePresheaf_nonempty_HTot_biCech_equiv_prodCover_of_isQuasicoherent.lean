/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_DoubleComplex
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_BiCech
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_IterCech
public import HodgeLean.Ported.FLT.Theorems.Thm_DoubleComplex_nonempty_HTot_transpose_equiv
public import HodgeLean.Ported.FLT.Theorems.Thm_DoubleComplex_nonempty_HTot_equiv_of_rows_exact_of_augmentation
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_iterCech_rows_exact_of_isQuasicoherent
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_iterCech_cols_exact_of_isQuasicoherent
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

public theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (haff : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤) :
    Nonempty (DoubleComplex.HTot ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) 0 ≃ₗ[R]
        (OModulePresheaf.ofModules π N).H0 (𝔄.prodCover 𝔅 haff hcov)) ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.HTot ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) (n + 1) ≃ₗ[R]
        (OModulePresheaf.ofModules π N).HSucc (𝔄.prodCover 𝔅 haff hcov) n) := by
  classical
  set F := OModulePresheaf.ofModules π N with hF
  set ℭ := 𝔄.prodCover 𝔅 haff hcov with hℭ
  have hrefine : ∀ k, ∃ j, ℭ.U k ≤ 𝔅.U j := fun k => ⟨(ofLex k).2, inf_le_right⟩

  obtain ⟨hinj, hker, hrows⟩ :=
    OModulePresheaf.iterCech_rows_exact_of_isQuasicoherent π N hN 𝔄 𝔅 haff ℭ
  obtain ⟨⟨e1⟩, e1'⟩ := DoubleComplex.nonempty_HTot_equiv_of_rows_exact_of_augmentation
    (F.iterCech 𝔄 𝔅 ℭ.toOpenFamily)
    (fun m => DoubleComplex.Tot (F.biCech 𝔄 𝔅) m)
    (fun m => DoubleComplex.dTot (F.biCech 𝔄 𝔅) m)
    (fun m => OModulePresheaf.IterCech.augTot F 𝔄 𝔅 ℭ.toOpenFamily m)
    hinj (fun m => OModulePresheaf.IterCech.dV_comp_augTot F 𝔄 𝔅 ℭ.toOpenFamily m) hker hrows

  obtain ⟨hinjC, hkerC, hcols⟩ :=
    OModulePresheaf.iterCech_cols_exact_of_isQuasicoherent π N hN 𝔄 𝔅 haff hcov ℭ hrefine
  obtain ⟨⟨e2⟩, e2'⟩ := DoubleComplex.nonempty_HTot_equiv_of_rows_exact_of_augmentation
    (DoubleComplex.transpose (F.iterCech 𝔄 𝔅 ℭ.toOpenFamily))
    (fun r => F.cochain ℭ r) (fun r => F.d ℭ r)
    (fun r => OModulePresheaf.IterCech.augCech F 𝔄 𝔅 ℭ r)
    hinjC (fun r => OModulePresheaf.IterCech.dH_comp_augCech F 𝔄 𝔅 ℭ r) hkerC (fun p r => hcols r p)
  have t := fun n => DoubleComplex.nonempty_HTot_transpose_equiv (F.iterCech 𝔄 𝔅 ℭ.toOpenFamily) n
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨t0⟩ := t 0
    refine ⟨(Submodule.quotEquivOfEqBot _ rfl).trans (e1.symm.trans (t0.symm.trans e2))⟩
  · obtain ⟨tn⟩ := t (n + 1)
    obtain ⟨f1⟩ := e1' n
    obtain ⟨f2⟩ := e2' n
    exact ⟨f1.symm.trans (tn.symm.trans f2)⟩
