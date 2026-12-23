/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_ringEquiv_tensor_sections_baseChange_inter.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OrderedAffineCoverComap
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_ringEquiv_tensor_sections_baseChange_inter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Scheme.TwoAffineOpenCover

universe u
theorem AlgebraicGeometry.Scheme.OrderedAffineCover.exists_ringEquiv_tensor_sections_baseChange_inter
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (𝒰 : X.OrderedAffineCover) (A : Type u) [CommRing A] [Algebra R A] {i : ℕ} (s : 𝒰.Idx i) :
    letI := algebraOfHom π (𝒰.inter s)
    letI := algebraOfHom (pullback.snd π (specMap R A)) ((𝒰.baseChange π A).inter s)
    ∃ σ : (A ⊗[R] Γ(X, 𝒰.inter s)) ≃+* Γ(pullback π (specMap R A), (𝒰.baseChange π A).inter s),
      (∀ x : Γ(X, 𝒰.inter s),
        σ ((1 : A) ⊗ₜ[R] x) =
          ((pullback π (specMap R A)).presheaf.map (homOfLE (𝒰.baseChange_inter_le π A s)).op).hom
            (((pullback.fst π (specMap R A)).app (𝒰.inter s)).hom x)) ∧
      (∀ a : A, σ (a ⊗ₜ[R] (1 : Γ(X, 𝒰.inter s))) = algebraMap A Γ(pullback π (specMap R A), (𝒰.baseChange π A).inter s) a) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_ringEquiv_tensor_sections_baseChange_inter.solution
