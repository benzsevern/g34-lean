/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ProjSpaceCech_GradedModule_nonempty_HEquiv_pi.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_ProjSpaceCech_GradedModule_nonempty_HEquiv_pi

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

theorem _root_.HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule.nonempty_HEquiv_pi {R : Type u} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] (D : ι → ProjSpaceCech.GradedModule R n) (i : ℕ) :
    Nonempty (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.pi D) i ≃ₗ[R] (∀ k, ProjSpaceCech.GradedModule.H (D k) i)) := by p2m_exact_reverting @_root_.P2MW.S_ProjSpaceCech_GradedModule_nonempty_HEquiv_pi.solution
