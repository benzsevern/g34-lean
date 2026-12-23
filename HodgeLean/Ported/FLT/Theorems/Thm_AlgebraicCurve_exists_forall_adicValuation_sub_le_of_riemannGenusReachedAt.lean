/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicCurve_exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt.lean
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
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicCurve_exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

namespace AlgebraicCurve
theorem exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (S : Set (Place K F)) {v₀ : Place K F} (hv₀ : v₀ ∉ S) (D : Divisor K F)
    (α : Place K F → F) (hα : {v | v ∈ S ∧ ¬ v.adicValuation (α v) ≤ WithZero.exp (D v)}.Finite) :
    ∃ f : F, ∀ v ∈ S, v.adicValuation (α v - f) ≤ WithZero.exp (D v) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt.solution
end AlgebraicCurve
