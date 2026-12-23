/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk.lean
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
public import HodgeLean.Ported.FLT.P2M.Sol.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

theorem ProjSpaceCech.GradedModule.exists_forall_H_zero_pi_FD_shift_eq_sec_mk
    (R : Type u) [CommRing R] (n : ℕ) {ι : Type} [Fintype ι] (e : ι → ℤ) :
    ∃ d₁ : ℤ, ∀ d : ℤ, d₁ ≤ d →
      ∀ c : ProjSpaceCech.GradedModule.H
          (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d) 0,
        ∃ f : (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)).M,
          f ∈ (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)).grade d ∧
          ∃ hf : f ∈ (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d).grade
              (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
            ∀ s : ProjSpaceCech.Idx n 0,
              (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d
                  (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d) 0))
                from c).1 s =
                ProjSpaceCech.GradedModule.sec.mk
                  (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d)
                  (ProjSpaceCech.Idx.img n s) ⟨0, fun _ _ => rfl, f, hf⟩ := by p2m_exact_reverting @_root_.P2MW.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk.solution
