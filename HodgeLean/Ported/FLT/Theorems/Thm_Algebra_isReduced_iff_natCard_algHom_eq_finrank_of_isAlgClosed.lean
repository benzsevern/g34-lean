/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Algebra_isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Algebra_isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u v w

theorem Algebra.isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed
    (k : Type u) [Field k] [PerfectField k]
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A] :
    IsReduced A ↔ Nat.card (A →ₐ[k] K) = Module.finrank k A := by p2m_exact_reverting @_root_.P2MW.S_Algebra_isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed.solution
