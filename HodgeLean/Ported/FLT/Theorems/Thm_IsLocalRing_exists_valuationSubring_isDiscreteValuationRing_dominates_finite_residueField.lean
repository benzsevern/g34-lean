/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_IsLocalRing_exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_IsLocalRing_exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u v w

p2m_open "IsLocalRing~exists_valuationSubring_isDiscreteValuationRing_dominates"

theorem IsLocalRing.exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (hA : ringKrullDim A = 1)
    [Finite (ResidueField A)]
    {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
    {L : Type w} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] :
    ∃ V : ValuationSubring L, IsDiscreteValuationRing ↥V ∧
      (∀ a : A, algebraMap A L a ∈ V) ∧
      (∀ a : A, a ∈ maximalIdeal A ↔ algebraMap A L a ∈ V.nonunits) ∧
      Finite (ResidueField ↥V) := by p2m_exact_reverting @_root_.P2MW.S_IsLocalRing_exists_valuationSubring_isDiscreteValuationRing_dominates_finite_residueField.solution
