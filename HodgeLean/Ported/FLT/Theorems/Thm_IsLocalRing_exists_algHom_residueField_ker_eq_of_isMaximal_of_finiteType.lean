/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_IsLocalRing_exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_IsLocalRing_exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u v

open IsLocalRing

theorem IsLocalRing.exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType
    {A : Type u} [CommRing A] [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    {C : Type v} [CommRing C] [Algebra A C] [Algebra.FiniteType A C]
    (y : Ideal C) [y.IsMaximal] (hy : (maximalIdeal A).map (algebraMap A C) ≤ y) :
    ∃ ψ : C →ₐ[A] ResidueField A, RingHom.ker ψ.toRingHom = y := by p2m_exact_reverting @_root_.P2MW.S_IsLocalRing_exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType.solution
