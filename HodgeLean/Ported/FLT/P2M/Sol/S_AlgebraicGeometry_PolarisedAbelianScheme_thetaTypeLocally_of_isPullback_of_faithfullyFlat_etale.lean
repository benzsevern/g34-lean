/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_congr_and_id
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_of_isPullback_comp
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_trans
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

public theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)]
    {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
    (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S')
    (h : PolarisedAbelianScheme.IsPullback (algebraMap S S') u u') (hu' : PolarisedAbelianScheme.ThetaTypeLocally δ S' u') :
    PolarisedAbelianScheme.ThetaTypeLocally δ S u := by
  intro R _ _ ζ hζ hζ'
  letI algS' : Algebra S' (R ⊗[S] S') := Algebra.TensorProduct.rightAlgebra
  have hζ₁ : (algebraMap R (R ⊗[S] S') ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζ₁' : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (algebraMap R (R ⊗[S] S') ζ) ^ j) := by
    intro j hj hj'
    have h1 := (hζ' j hj hj').map (algebraMap R (R ⊗[S] S'))
    rwa [map_sub, map_one, map_pow] at h1
  obtain ⟨R', _, _, hff, het, X', e, hX', had⟩ := hu' (R ⊗[S] S') (algebraMap R (R ⊗[S] S') ζ) hζ₁ hζ₁'
  haveI := hff
  haveI := het
  letI algRR' : Algebra R R' := ((algebraMap (R ⊗[S] S') R').comp (algebraMap R (R ⊗[S] S'))).toAlgebra
  haveI : IsScalarTower R (R ⊗[S] S') R' :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R ⊗[S] S') (A := R') (fun _ => rfl)
  refine ⟨R', inferInstance, inferInstance, Module.FaithfullyFlat.trans R (R ⊗[S] S') R',
    Algebra.Etale.comp R (R ⊗[S] S') R', X', e, ?_, had⟩
  have h2 := PolarisedAbelianScheme.IsPullback.trans (algebraMap S S')
    ((algebraMap (R ⊗[S] S') R').comp (algebraMap S' (R ⊗[S] S'))) u u' X'.toPolarisedAbelianScheme h hX'
  refine PolarisedAbelianScheme.IsPullback.congr_and_id.1 _ _ _ _ ?_ h2
  refine RingHom.ext fun s => ?_
  simp only [RingHom.comp_apply]
  change algebraMap (R ⊗[S] S') R' ((1 : R) ⊗ₜ[S] algebraMap S S' s) =
    algebraMap (R ⊗[S] S') R' (algebraMap R (R ⊗[S] S') (algebraMap S R s))
  congr 1
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
