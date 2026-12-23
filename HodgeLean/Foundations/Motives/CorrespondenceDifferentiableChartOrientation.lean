/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: HodgeConjecture, https://github.com/Paul-Lez/HodgeConjecture
Commit: 2ead713179628a3c738197d5996f51c8a9c886ac
File: Other/AlgebraicTopology/LocalHomology/ChartFundamentalClassInvariance.lean
  Copyright 2026 The Formal Conjectures Authors.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Motives.CorrespondenceAnalyticManifoldLocalOrientation

@[expose] public section

/-! # Exact chart orientation from pointwise complex differentiability -/
noncomputable section
open CategoryTheory Topology Filter AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {M : Type} [TopologicalSpace M] (d : ℕ)

/-- Pointwise complex differentiability of both coordinate transitions gives
exact equality of the original chart-local orientation classes. -/
theorem localClassOfChart_eq_of_differentiableAt_transition
    (e e' : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hf : DifferentiableAt ℂ (fun v ↦ e' (e.symm v)) (e x))
    (hg : DifferentiableAt ℂ (fun v ↦ e (e'.symm v)) (e' x)) :
    localClassOfChart d e x hx = localClassOfChart d e' x hx' := by
  let f : (Fin d → ℂ) → (Fin d → ℂ) := fun v ↦ e' (e.symm v)
  let g : (Fin d → ℂ) → (Fin d → ℂ) := fun v ↦ e (e'.symm v)
  let T := fderiv ℂ f (e x)
  let S := fderiv ℂ g (e' x)
  have hfN : HasFDerivAt f T (e x) := hf.hasFDerivAt
  have hgN : HasFDerivAt g S (e' x) := hg.hasFDerivAt
  have hfx : f (e x) = e' x := by
    change e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  have hgAt : HasFDerivAt g S (f (e x)) := by
    rw [hfx]
    exact hgN
  have hcomp : HasFDerivAt (g ∘ f) (S.comp T) (e x) := hgAt.comp (e x) hfN
  let t := e.symm.trans e'
  have hsource : e x ∈ t.source := by
    change e x ∈ (e.symm.trans e').source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e x) ∈ e'.source
    rw [e.left_inv hx]
    exact hx'
  have hlocalInverse : (g ∘ f) =ᶠ[nhds (e x)] id := by
    filter_upwards [t.open_source.mem_nhds hsource] with v hv
    change t.symm (t v) = v
    exact t.left_inv hv
  have hcompId : HasFDerivAt id (S.comp T) (e x) :=
    hcomp.congr_of_eventuallyEq hlocalInverse.symm
  have hST : S.comp T = ContinuousLinearMap.id ℂ (Fin d → ℂ) :=
    hcompId.unique (hasFDerivAt_id (e x))
  have hT : Function.Injective T := by
    intro a b hab
    calc
      a = (S.comp T) a := by rw [hST, ContinuousLinearMap.id_apply]
      _ = (S.comp T) b := congrArg S hab
      _ = b := by rw [hST, ContinuousLinearMap.id_apply]
  have hfP : HasFDerivAt f T (e x) :=
    (piHasFDerivAt_iff_normed d f T (e x)).mpr hfN
  exact localClassOfChart_eq_of_hasFDerivAt_transition d e e' x hx hx' T hT hfP

end HodgeLean.Foundations.Motives
