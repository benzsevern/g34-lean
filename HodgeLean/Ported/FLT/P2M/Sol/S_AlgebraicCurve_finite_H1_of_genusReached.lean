/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicCurve_finite_H1_of_genusReached.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_Repartitions
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_AdelicIndex
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicCurve_indexOfSpecialty_eq_of_genusReached
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicCurve_mem_adeleSpace_iff_mem_repartitions
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicCurve_mem_repartitionsOf_iff_coe_mem_adeleBdd
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_AlgebraicCurve_finite_H1_of_genusReached

set_option autoImplicit false

open AlgebraicCurve in
public theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K (H1 D) := by
  obtain ⟨hfin, -⟩ := indexOfSpecialty_eq_of_genusReached h D
  let e : ↥(adeleSpace K F) →ₗ[K] ↥(repartitions K F) :=
    { toFun := fun a => ⟨(a : Place K F → F), mem_adeleSpace_iff_mem_repartitions.mp a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : ↥(adeleSpace K F) →ₗ[K] H1 D := (repartitionsOf D ⊔ principalRepartitions K F).mkQ ∘ₗ e
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨(β : Place K F → F), mem_adeleSpace_iff_mem_repartitions.mpr β.2⟩, ?_⟩
    rfl
  have hker : adeleBddPrincipal K F D ≤ LinearMap.ker φ := by
    refine sup_le ?_ ?_
    · intro a ha
      rw [LinearMap.mem_ker]
      show Submodule.Quotient.mk (e a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left (mem_repartitionsOf_iff_coe_mem_adeleBdd.mpr ha)
    · intro a ha
      rw [LinearMap.mem_ker]
      show Submodule.Quotient.mk (e a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨f, hf⟩ := LinearMap.mem_range.mp ha
      refine Submodule.mem_sup_right (mem_principalRepartitions_iff.mpr ⟨f, ?_⟩)
      funext v
      have hv := congrFun hf v
      rw [diagonalHom_apply] at hv
      exact hv.symm
  have hψ : Function.Surjective ((adeleBddPrincipal K F D).liftQ φ hker) := by
    intro q
    obtain ⟨a, rfl⟩ := hφ q
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  exact Module.Finite.of_surjective _ hψ
