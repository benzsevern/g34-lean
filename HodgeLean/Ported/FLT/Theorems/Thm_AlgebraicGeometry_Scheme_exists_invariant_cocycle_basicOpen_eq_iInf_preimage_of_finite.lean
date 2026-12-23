/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

theorem AlgebraicGeometry.Scheme.exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite
    (X : Scheme.{0}) (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X)
    (r : ℕ) (U : Fin r → X.Opens) (w : ∀ i j : Fin r, Γ(X, U i)) (hw1 : ∀ i, w i i = 1)
    (hw2 : ∀ i j k : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
          X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k))
    (hw3 : ∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j) :
    ∃ (U' : Fin r → X.Opens) (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).asIso.hom ⁻¹ᵁ U' i = U' i)
      (w' : ∀ i j : Fin r, Γ(X, U' i)),
      (∀ i, U' i = ⨅ γ : Γ, (ρ γ).asIso.hom ⁻¹ᵁ U i) ∧
      (∀ i, w' i i = 1) ∧
      (∀ i j k : Fin r,
        X.presheaf.map (homOfLE (inf_le_left : U' i ⊓ U' j ≤ U' i)).op (w' i k) =
          X.presheaf.map (homOfLE (inf_le_left : U' i ⊓ U' j ≤ U' i)).op (w' i j) *
            X.presheaf.map (homOfLE (inf_le_right : U' i ⊓ U' j ≤ U' j)).op (w' j k)) ∧
      (∀ i j : Fin r, X.basicOpen (w' i j) = U' i ⊓ U' j) ∧
      (∀ (γ : Γ) (i j : Fin r), (ρ γ).asIso.hom.appLE (U' i) (U' i) (le_of_eq (hinv γ i).symm) (w' i j) = w' i j) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite.solution
