/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes
    {C : Type u} [CommRing C] [IsNoetherianRing C] (hfin : ∀ (m : Ideal C) [m.IsMaximal], Finite (C ⧸ m))
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of C)) [LocallyOfFiniteType g]
    (x : X) (t : ↥(Spec (CommRingCat.of C))) (ht : IsClosed ({t} : Set ↥(Spec (CommRingCat.of C))))
    (hxt : g.base x ⤳ t) (hne : g.base x ≠ t)
    (hcov : ∀ p : Ideal C, p.IsPrime → (g.base x).asIdeal ≤ p → p ≤ t.asIdeal → p = (g.base x).asIdeal ∨ p = t.asIdeal) :
    ∃ S : ValuativeCommSq g, IsDiscreteValuationRing S.R ∧ Finite (IsLocalRing.ResidueField S.R) ∧
      S.i₂.base (IsLocalRing.closedPoint S.R) = t ∧ Set.range S.i₁.base ⊆ closure {x} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_valuativeCommSq_isDiscreteValuationRing_finite_residueField_of_specializes.solution
