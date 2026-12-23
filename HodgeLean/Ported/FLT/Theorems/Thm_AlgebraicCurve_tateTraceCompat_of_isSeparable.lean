/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicCurve_tateTraceCompat_of_isSeparable.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
public import HodgeLean.Ported.FLT.Definitions.Def_ModularCurve_CanonicalDivisor
public import HodgeLean.Ported.FLT.Definitions.Def_ModularCurve_CanonicalDivisorUniformizer
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_Repartitions
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_AdelicIndex
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_CanonicalDivisor
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_LocalResidue
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_DivisorPushPull
public import HodgeLean.Ported.FLT.Definitions.Def_DedekindDomain_AdicValuation_InlineSpecific
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_PlaceCompletion
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_TateResidueCurrency
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicCurve_tateTraceCompat_of_isSeparable


@[expose] public section

theorem AlgebraicCurve.tateTraceCompat_of_isSeparable
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F] [AlgebraicCurve.HasCanonicalLocalResidueKStar K E]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue] [∀ v : AlgebraicCurve.Place K E, v.FiniteResidue]
    (hfinF : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K F)
    (hfinE : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K E) :
    ModularCurve.KwF4gRRTate.KwF4gRRTateTraceCompat K F E hfinF hfinE := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_tateTraceCompat_of_isSeparable.solution
