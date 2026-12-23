/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_orderedAffineCover_card_eq_of_isAffineHom_of_topologicalKrullDim_lt.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_orderedAffineCover_card_eq_of_isAffineHom_of_topologicalKrullDim_lt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.exists_orderedAffineCover_card_eq_of_isAffineHom_of_topologicalKrullDim_lt
    {k : Type u} [Field k] [Infinite k] {N : ℕ} {X : Scheme.{u}} [NoetherianSpace X]
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) [IsAffineHom φ]
    {n : ℕ} (hdim : topologicalKrullDim X < n) :
    ∃ 𝒦 : X.OrderedAffineCover, Fintype.card 𝒦.ι = n ∧
      ∀ i : 𝒦.ι, ∃ ℓ : MvPolynomial (Fin (N + 1)) k,
        ℓ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 1 ∧
        𝒦.U i = φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ℓ := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_orderedAffineCover_card_eq_of_isAffineHom_of_topologicalKrullDim_lt.solution
