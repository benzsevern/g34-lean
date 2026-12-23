/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ProjSpaceCech_GradedModule_finite_cohomology_of_isFG.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import HodgeLean.Ported.FLT.Theorems.Thm_ProjSpaceCech_GradedModule_Presentation_finite_H_of_ses
public import HodgeLean.Ported.FLT.Theorems.Thm_ProjSpaceCech_GradedModule_Presentation_ker_isFG
public import HodgeLean.Ported.FLT.Theorems.Thm_ProjSpaceCech_GradedModule_finite_cohomology_pi_FD
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_ProjSpaceCech_GradedModule_finite_cohomology_of_isFG

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "GradedModule GradedModule.H GradedModule.subsingleton_cohomology_of_lt GradedModule.Presentation GradedModule.IsFG GradedModule.Presentation.finite_H_of_ses GradedModule.Presentation.ker_isFG GradedModule.finite_cohomology_pi_FD"
p2m_export "HodgeLean.Ported.FLT.ProjSpaceCech" "GradedModule.finite_cohomology_pi_FD"
p2m_export "HodgeLean.Ported.FLT.ProjSpaceCech" "GradedModule.Presentation.finite_H_of_ses"
p2m_export "HodgeLean.Ported.FLT.ProjSpaceCech" "GradedModule.Presentation.ker_isFG"
p2m_open "ProjSpaceCech"

section Main

variable {R : Type u} [CommRing R] {n : ℕ}

namespace GradedModule
p2m_export "ProjSpaceCech.GradedModule" "H subsingleton_cohomology_of_lt Presentation IsFG Presentation.finite_H_of_ses Presentation.ker_isFG finite_cohomology_pi_FD"
p2m_export "HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule" "finite_cohomology_pi_FD"
p2m_export "HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule" "Presentation.finite_H_of_ses"
p2m_export "HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule" "Presentation.ker_isFG"
end GradedModule
p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.finite_cohomology_of_isFG' [IsNoetherianRing R] (D : GradedModule R n)
    (hD : GradedModule.IsFG D) (i : ℕ) :
    Module.Finite R (GradedModule.H D i) := by

  suffices h : ∀ i, ∀ (D' : GradedModule R n), GradedModule.IsFG D' →
      Module.Finite R (GradedModule.H D' i) from h i D hD
  intro i
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨n, fun m hm D' _ => ?_⟩
    haveI := GradedModule.subsingleton_cohomology_of_lt D' hm
    infer_instance
  | step i IH =>
    intro D' ⟨σ⟩
    refine HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule.Presentation.finite_H_of_ses σ i ?_ ?_
    · exact HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule.finite_cohomology_pi_FD R n σ.d₀ i
    · exact IH (i + 1) (Nat.lt_succ_self i) σ.ker (HodgeLean.Ported.FLT.ProjSpaceCech.GradedModule.Presentation.ker_isFG σ)

end Main

end ProjSpaceCech

public theorem solution {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} (D : ProjSpaceCech.GradedModule R n)
    (hD : ProjSpaceCech.GradedModule.IsFG D) (i : ℕ) : Module.Finite R (ProjSpaceCech.GradedModule.H D i) :=
  ProjSpaceCech.GradedModule.finite_cohomology_of_isFG' D hD i

end
