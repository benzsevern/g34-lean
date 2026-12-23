/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Algebra_FormallySmooth_existsUnique_algHom_apply_eq_of_isNilpotent.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Algebra_FormallySmooth_existsUnique_algHom_apply_eq_of_isNilpotent

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u v w

theorem Algebra.FormallySmooth.existsUnique_algHom_apply_eq_of_isNilpotent
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallySmooth R A]
    (e : A →ₐ[R] R) {g : ℕ} (x : Fin g → A) (hx : ∀ i, e (x i) = 0)
    (hgen : RingHom.ker e ≤ Ideal.span (Set.range x) ⊔ RingHom.ker e ^ 2)
    (hind : ∀ c : Fin g → R, (∑ i, c i • x i) ∈ RingHom.ker e ^ 2 → c = 0)
    {C : Type w} [CommRing C] [Algebra R C] (J : Ideal C) (hJ : IsNilpotent J)
    (c : Fin g → C) (hc : ∀ i, c i ∈ J) :
    ∃! φ : A →ₐ[R] C, (∀ a : A, e a = 0 → φ a ∈ J) ∧ ∀ i, φ (x i) = c i := by p2m_exact_reverting @_root_.P2MW.S_Algebra_FormallySmooth_existsUnique_algHom_apply_eq_of_isNilpotent.solution
