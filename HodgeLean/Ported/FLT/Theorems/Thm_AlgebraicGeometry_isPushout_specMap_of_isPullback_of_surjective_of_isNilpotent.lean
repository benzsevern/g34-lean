/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent
    {R C C' C₀ : CommRingCat.{u}} {fst : R ⟶ C} {snd : R ⟶ C'} {q : C ⟶ C₀} {q' : C' ⟶ C₀}
    (H : IsPullback fst snd q q') (hq' : Function.Surjective q'.hom)
    (hnil : ∀ x ∈ RingHom.ker q'.hom, IsNilpotent x) :
    IsPushout (Spec.map q) (Spec.map q') (Spec.map fst) (Spec.map snd) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent.solution
