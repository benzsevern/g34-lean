/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicCurve_Place_ord_neg.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicCurve_Place_ord_algebraMap
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicCurve_Place_ord_neg

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Place.ord_algebraMap"
p2m_export "HodgeLean.Ported.FLT.AlgebraicCurve" "Place.ord_algebraMap"
namespace FF2S
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_neg (v : Place K F) (f : F) : v.ord (-f) = v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [neg_eq_neg_one_mul, v.ord_mul (neg_ne_zero.mpr one_ne_zero) hf,
      show (-1 : F) = algebraMap K F (-1) by simp, (HodgeLean.Ported.FLT.AlgebraicCurve.Place.ord_algebraMap v), zero_add]

end AlgebraicCurve.FF2S

public theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F) (f : F) :
    v.ord (-f) = v.ord f :=
  AlgebraicCurve.FF2S.ord_neg v f
