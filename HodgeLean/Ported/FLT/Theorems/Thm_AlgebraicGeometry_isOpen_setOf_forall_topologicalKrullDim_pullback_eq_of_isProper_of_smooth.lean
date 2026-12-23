/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~smoothOfRelativeDimension_of_irreducibleSpace"

universe u

theorem AlgebraicGeometry.isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f]
    (hirr : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth.solution
