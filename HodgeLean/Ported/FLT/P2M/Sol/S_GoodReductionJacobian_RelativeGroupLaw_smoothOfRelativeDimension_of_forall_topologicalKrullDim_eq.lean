/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawFibre
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_smoothOfRelativeDimension_of_smooth_of_forall_fiber
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology

public theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (G : RelativeGroupLaw R f) (n : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = n) :
    SmoothOfRelativeDimension n f := by
  apply AlgebraicGeometry.smoothOfRelativeDimension_of_smooth_of_forall_fiber f n
  intro s

  haveI hsm : Smooth (RelativeGroupLaw.fibreStr f s) := by
    dsimp only [RelativeGroupLaw.fibreStr]
    infer_instance
  obtain ⟨d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing (G.fibre s)
  haveI := hd

  have hx₀ : (G.one (𝟙 (Spec (CommRingCat.of R)))).1.base s ∈ f.base ⁻¹' {s} := by
    show f.base ((G.one (𝟙 (Spec (CommRingCat.of R)))).1.base s) = s
    have h := (G.one (𝟙 (Spec (CommRingCat.of R)))).2
    have := congrArg (fun φ => φ.base s) h
    simpa using this
  let e₁ : ↥(RelativeGroupLaw.fibreScheme f s) ≃ₜ ↥(f.base ⁻¹' {s}) := f.fiberHomeo s
  let x₁ : ↥(RelativeGroupLaw.fibreScheme f s) := e₁.symm ⟨_, hx₀⟩

  have hK : topologicalKrullDim ↥(RelativeGroupLaw.fibreScheme f s) = n := by
    rw [← hdim s]
    exact IsHomeomorph.topologicalKrullDim_eq e₁ e₁.isHomeomorph

  set y : ↥(Spec (CommRingCat.of (RelativeGroupLaw.baseResidueField s))) := (RelativeGroupLaw.fibreStr f s).base x₁ with hy
  have huniv : (RelativeGroupLaw.fibreStr f s).base ⁻¹' {y} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    show (RelativeGroupLaw.fibreStr f s).base x = y
    exact Subsingleton.elim _ _
  have hK' : topologicalKrullDim ↥((RelativeGroupLaw.fibreStr f s).base ⁻¹' {y}) = n := by
    rw [← hK]
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)).isHomeomorph
  have hd' := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    (RelativeGroupLaw.fibreStr f s) d y ⟨x₁, rfl⟩
  rw [hK'] at hd'
  have hdn : ((n : ℕ∞) : WithBot ℕ∞) = ((d : ℕ) : ℕ∞) := hd'
  have hdn' : d = n := by
    have : (n : ℕ∞) = (d : ℕ∞) := by exact_mod_cast hdn
    exact_mod_cast this.symm
  subst hdn'
  exact hd
