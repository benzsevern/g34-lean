/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: HodgeConjecture, https://github.com/Paul-Lez/HodgeConjecture
Commit: 2ead713179628a3c738197d5996f51c8a9c886ac
File: HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean
  Copyright 2026 The Formal Conjectures Authors.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparison
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Sheaf cohomology of the constant sheaf `ℚ` on a manifold is singular cohomology (unit C18, data)

The hypotheses of main's comparison `HodgeLean.Topology.RationalSheafComparison.comparison`
(a basis of contractible open sets, Hausdorff, every open subset paracompact) hold on every
σ-compact Hausdorff space with an atlas modelled on a finite-dimensional real normed space
(`exists_contractibleOpen_le_of_chartedSpace`, `paracompactSpace_opens_of_chartedSpace`), so
the comparison is a `ℚ`-linear equivalence there (`sheafH_constant_equiv_singular`).

Scope: general topology and sheaf theory; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold
open HodgeLean.Topology

namespace HodgeLean.Foundations.Library.SheafSingular

/-- On a space with an atlas modelled on a real normed space, every neighbourhood of a point
contains an open neighbourhood homeomorphic to a ball of the model, hence contractible. Source:
Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, Definition III.1.1 (homologically locally
connected spaces; manifolds are locally contractible), citation not checked against the text;
Mathlib `Metric.contractibleSpace_ball`, `OpenPartialHomeomorph.homeomorphOfImageSubsetSource`.
PAPER: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, l.467 (the local system
`Hom_{K[G]}(V_σ, R¹a_*K)`, whose fibre at `b` is the cohomology of the compact curve `C_b`). -/
theorem exists_contractibleOpen_le_of_chartedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (x : M) (U : Opens M) (hxU : x ∈ U) :
    ∃ V : Opens M, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U := by
  let e := chartAt E x
  have hxsource : x ∈ e.source := mem_chart_source E x
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (U : Set M)) :=
    e.isOpen_inter_preimage_symm U.2
  have hximage : e x ∈ e.target ∩ e.symm ⁻¹' (U : Set M) := by
    refine ⟨e.map_source hxsource, ?_⟩
    rwa [Set.mem_preimage, e.left_inv hxsource]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hopen.mem_nhds hximage)
  let V : Opens M :=
    ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r, e.isOpen_inter_preimage Metric.isOpen_ball⟩
  have hxV : x ∈ V := ⟨hxsource, Metric.mem_ball_self hr⟩
  have hVsource : (V : Set M) ⊆ e.source := Set.inter_subset_left
  have himage : e '' (V : Set M) = Metric.ball (e x) r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      have hytarget : y ∈ e.target := (hball hy).1
      refine ⟨e.symm y, ⟨e.map_target hytarget, ?_⟩, e.right_inv hytarget⟩
      rwa [Set.mem_preimage, e.right_inv hytarget]
  have hVcontractible : ContractibleSpace V := by
    haveI : ContractibleSpace (Metric.ball (e x) r) := Metric.contractibleSpace_ball hr
    exact (e.homeomorphOfImageSubsetSource hVsource himage).contractibleSpace
  have hVU : V ≤ U := by
    intro z hz
    have hzU : e.symm (e z) ∈ (U : Set M) := (hball hz.2).2
    rwa [e.left_inv hz.1] at hzU
  exact ⟨V, hxV, hVcontractible, hVU⟩

/-- Every open subset of a σ-compact Hausdorff space with an atlas modelled on a finite-dimensional
real normed space is paracompact (the space is metrizable, and so is every subspace). Source:
Munkres, *Topology*, 2nd ed. (2000), §41, Theorem 41.4 (every metrizable space is paracompact; A. H.
Stone), citation not checked against the text; Mathlib `Manifold.metrizableSpace`,
`EMetric.instParacompactSpace`. PAPER: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`,
l.467. -/
theorem paracompactSpace_opens_of_chartedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [SigmaCompactSpace M] [T2Space M] (U : Opens M) :
    ParacompactSpace U := by
  haveI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  haveI : TopologicalSpace.MetrizableSpace (U : Set M) := inferInstance
  letI := TopologicalSpace.metrizableSpaceMetric (U : Set M)
  exact (inferInstance : ParacompactSpace (U : Set M))

/-- The sheaf cohomology `Hⁿ(X; ℚ)` of the constant sheaf `ℚ` (Mathlib's `Sheaf.H`, the `Ext`
groups out of the constant sheaf `ℤ`; F1's `c(X).obj ℚ` is the same sheaf) on a σ-compact
Hausdorff space with an atlas modelled on a finite-dimensional real normed space, as a
`ℚ`-linear equivalence with rational singular cohomology: the inverse of main's canonical
comparison `RationalSheafComparison.comparison`
(`sheafH_constant_equiv_singular_symm_apply`). Compact manifolds, such as the compact curves of
a `GaloisCurveCover`, are covered.
Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, Theorem III.1.1 (singular and
sheaf cohomology agree on paracompact HLC spaces), citation not checked against the text; main
`RationalSheafComparison.comparison_linearEquiv`.
PAPER: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, l.467 (`R¹a_*K` at `b` is
`H¹(C_b; K)`, read as singular cohomology). -/
-- choice-def: inverse of a bijective canonical map; see sheafH_constant_equiv_singular_symm_apply
def sheafH_constant_equiv_singular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : TopCat.{0}) [ChartedSpace E X] [SigmaCompactSpace X]
    [T2Space X] (n : ℕ) :
    Sheaf.H (RationalSheafComparison.constants X) n ≃ₗ[ℚ] Cohomology ℚ X n :=
  haveI : ∀ U : Opens X, ParacompactSpace U :=
    fun U => paracompactSpace_opens_of_chartedSpace (E := E) U
  (LinearEquiv.ofBijective
    (RationalSheafComparison.comparison X
      (exists_contractibleOpen_le_of_chartedSpace (E := E)) n).toRatLinearMap
    (RationalSheafComparison.comparison_linearEquiv X
      (exists_contractibleOpen_le_of_chartedSpace (E := E)) n).1).symm

end HodgeLean.Foundations.Library.SheafSingular
