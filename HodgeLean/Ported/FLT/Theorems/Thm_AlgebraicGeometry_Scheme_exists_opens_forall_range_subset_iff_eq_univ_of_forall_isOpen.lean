/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen
    (E : Scheme.{u})
    (U : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Set ↥(Spec (CommRingCat.of R)))
    (hUopen : ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), IsOpen (U R s))
    (hU : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ E),
      U R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (U R s)) :
    ∃ V : E.Opens,
      (∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E), s.base ⁻¹' (V : Set E) = U R s) ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        Set.range s.base ⊆ (V : Set E) ↔ U R s = Set.univ := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_exists_opens_forall_range_subset_iff_eq_univ_of_forall_isOpen.solution
