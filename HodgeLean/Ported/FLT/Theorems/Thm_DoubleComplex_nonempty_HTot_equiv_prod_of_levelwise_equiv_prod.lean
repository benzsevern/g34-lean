/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_DoubleComplex_nonempty_HTot_equiv_prod_of_levelwise_equiv_prod.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_DoubleComplex
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_BoundedCochainTensor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_DoubleComplex_nonempty_HTot_equiv_prod_of_levelwise_equiv_prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

theorem DoubleComplex.nonempty_HTot_equiv_prod_of_levelwise_equiv_prod
    {R : Type u} [CommRing R] (S A B : DoubleComplex.Bounded R)
    (e : ∀ p q : ℕ, S.C p q ≃ₗ[R] (A.C p q × B.C p q))
    (hH : ∀ (p q : ℕ) (x : S.C p q), e (p + 1) q (S.dH p q x) = (A.dH p q (e p q x).1, B.dH p q (e p q x).2))
    (hV : ∀ (p q : ℕ) (x : S.C p q), e p (q + 1) (S.dV p q x) = (A.dV p q (e p q x).1, B.dV p q (e p q x).2))
    (n : ℕ) :
    Nonempty (DoubleComplex.HTot S n ≃ₗ[R] (DoubleComplex.HTot A n × DoubleComplex.HTot B n)) := by p2m_exact_reverting @_root_.P2MW.S_DoubleComplex_nonempty_HTot_equiv_prod_of_levelwise_equiv_prod.solution
