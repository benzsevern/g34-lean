/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~isAffineOpen_preimage_and_faithfullyFlat_of_isFinite_of_flat_of_surjective"
open scoped TensorProduct

theorem AlgebraicGeometry.exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective
    {H M : Scheme.{u}} (q : H ⟶ M) [IsFinite q] [Flat q] [Etale q] (hqsurj : Function.Surjective q.base)
    {S : Type u} [CommRing S] (x : Spec (CommRingCat.of S) ⟶ M) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra S S'),
      Module.Finite S S' ∧ Module.FaithfullyFlat S S' ∧ Algebra.Etale S S' ∧
      ∃ y : Spec (CommRingCat.of S') ⟶ H, IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S S'))) y x q := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective.solution
