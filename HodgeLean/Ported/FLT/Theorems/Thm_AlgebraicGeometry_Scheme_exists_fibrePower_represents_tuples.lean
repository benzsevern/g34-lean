/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_exists_fibrePower_represents_tuples.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_exists_fibrePower_represents_tuples

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.exists_fibrePower_represents_tuples
    {B Y : Scheme.{u}} (πY : Y ⟶ B) (n : ℕ) :
    ∃ (P : Scheme.{u}) (πP : P ⟶ B) (q : Fin n → (P ⟶ Y)),
      (∀ l, q l ≫ πY = πP) ∧
      (∀ (T : Scheme.{u}) (t : T ⟶ B) (g : Fin n → (T ⟶ Y)), (∀ l, g l ≫ πY = t) →
        ∃! G : T ⟶ P, G ≫ πP = t ∧ ∀ l, G ≫ q l = g l) ∧
      (IsSeparated πY → IsSeparated πP) ∧
      (LocallyOfFiniteType πY → LocallyOfFiniteType πP) ∧
      (LocallyOfFinitePresentation πY → LocallyOfFinitePresentation πP) ∧
      (∀ U : Fin n → Y.Opens, (∀ l, IsClosed ((U l : Set Y))) → (∀ l, QuasiCompact ((U l).ι ≫ πY)) →
        IsClosed ((⨅ l, (q l) ⁻¹ᵁ (U l) : P.Opens) : Set P) ∧
        QuasiCompact ((⨅ l, (q l) ⁻¹ᵁ (U l)).ι ≫ πP)) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_exists_fibrePower_represents_tuples.solution
