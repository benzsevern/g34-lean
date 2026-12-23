module
-- shake: keep-all

public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Ehresmann units E1, E2 and E3: surjective differential, local and global lifts along submersions

A step of Ehresmann's theorem: if `f : M → N` is a `C^∞` submersion at `x` in Mathlib's normal-form
sense (`Manifold.IsSubmersionAt`), then `mfderiv I J f x` is surjective. This is a TODO of Mathlib's
`Geometry/Manifold/Submersion.lean`. Consumer: unit E2 (`exists_local_lift_of_isSubmersion`).

Proof: in the charts `h.domChart`, `h.codChart` of the submersion, `f` reads as
`Prod.fst ∘ h.equiv`, a surjective continuous linear map `P`. Near `x`,
`h.codChart.extend J ∘ f = P ∘ h.domChart.extend I`, so by the chain rule
`D(codChart) ∘ Df = P ∘ D(domChart)`. Both chart differentials are invertible (the charts lie in the
maximal atlas), hence `Df` is surjective. The pattern is Mathlib's proof of
`IsImmersionAtOfComplement.isDiffImmersionAt` (`Geometry/Manifold/Immersion.lean`).

Unit E2: for a `C^∞` submersion `f : X → Y` of finite-dimensional boundaryless manifolds, a chart
`extChartAt J y` of `Y` and a vector `w`, every `x₀` with `f x₀` in the chart has a neighbourhood
carrying a smooth section `s` of `TX` with `D(extChartAt J y ∘ f) (s x) = w`. Proof: the chart
representative `g = extChartAt J y ∘ f ∘ (extChartAt I x₀).symm` is `C^∞` on an open set and its
derivative is surjective at `extChartAt I x₀ x₀` (E1 and the invertible chart differentials). The
vector-space step `SubmersionLift.exists_contDiffOn_fderiv_apply_eq` gives a `C^∞` map `u` with
`fderiv ℝ g z (u z) = w` near that point (a right inverse `R` of the derivative and the inverse of the
invertible maps `fderiv ℝ g z ∘L R`). The section is `u ∘ extChartAt I x₀` read through the
tangent-bundle trivialization at `x₀`, whose fibre maps are the chart differentials
(`TangentBundle.continuousLinearMapAt_trivializationAt`).

Unit E3: if moreover `f` is proper, `X` is Hausdorff and second countable and `Y` is Hausdorff, and
`closedBall (c y) (2r)` lies in the target of `c = extChartAt J y`, then there is a global `C^∞`
vector field `V` on `X` with compact support and `D(c ∘ f) (V x) = w` wherever `c (f x)` lies in
`ball (c y) r`. Proof: Mathlib's partition of unity for sections
(`exists_contMDiffSection_forall_mem_convex_of_local`) applied to the convex sets
`{v | (x ∈ A₁ → D(c ∘ f) x v = w) ∧ (x ∉ W → v = 0)}`, where `A₁ = f⁻¹ (c.symm '' closedBall (c y) r)`
is closed (compact image in Hausdorff `Y`) and `W = f⁻¹ (c.source ∩ c⁻¹ ball (c y) (2r))` is open with
`A₁ ⊆ W`. Local sections: unit E2 near points of `W`, the zero section on the complement of `A₁`
elsewhere. The support lies in `f⁻¹ (c.symm '' closedBall (c y) (2r))`, compact by properness. -/

@[expose] public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Unit E1: a submersion at `x` has surjective differential at `x`.** If `f : M → N` is a `C^∞`
submersion at `x` (local normal form `(u, v) ↦ u` in charts of the maximal atlases), then
`mfderiv I J f x` is surjective.
Source: Mathlib `Mathlib/Geometry/Manifold/Submersion.lean` (rev fc4f59e577), module docstring
§TODO, item 2 (the differential of a submersion at `x` has a continuous right inverse, so it is
surjective), checked against source; proof pattern Mathlib
`Mathlib/Geometry/Manifold/Immersion.lean`, `IsImmersionAtOfComplement.isDiffImmersionAt`. -/
theorem isSubmersionAt_mfderiv_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {f : M → N} {x : M} (h : Manifold.IsSubmersionAt I J ∞ f x) :
    Function.Surjective (mfderiv I J f x) := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := ENat.one_le_iff_ne_zero_withTop.mpr (by simp)
  have hdom := IsManifold.maximalAtlas_subset_of_le hn h.domChart_mem_maximalAtlas
  have hcod := IsManifold.maximalAtlas_subset_of_le hn h.codChart_mem_maximalAtlas
  -- `f` read in the charts of the submersion: a surjective continuous linear map.
  let P : E →L[ℝ] E' :=
    (ContinuousLinearMap.fst ℝ E' h.complement).comp (h.equiv : E →L[ℝ] E' × h.complement)
  have hP : Function.Surjective P := fun v ↦ ⟨h.equiv.symm (v, 0), by simp [P]⟩
  have heq : (h.codChart.extend J ∘ f) =ᶠ[𝓝 x] (P ∘ h.domChart.extend I) := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with x' hx'
    trans ((h.codChart.extend J) ∘ f ∘ (h.domChart.extend I).symm ∘ (h.domChart.extend I)) x'
    · simp [h.domChart.left_inv hx']
    · exact h.writtenInCharts ((h.domChart.extend I).map_source' (by simpa))
  have hf : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt J 𝓘(ℝ, E') (h.codChart.extend J) (f x) :=
    h.codChart.mdifferentiableAt_extend hcod h.mem_codChart_source
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (h.domChart.extend I) x :=
    h.domChart.mdifferentiableAt_extend hdom h.mem_domChart_source
  have hcomp : mfderiv I 𝓘(ℝ, E') (h.codChart.extend J ∘ f) x =
      (mfderiv J 𝓘(ℝ, E') (h.codChart.extend J) (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x hψ hf
  have hcomp' : mfderiv I 𝓘(ℝ, E') (P ∘ h.domChart.extend I) x =
      P.comp (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) x) := by
    rw [mfderiv_comp x P.mdifferentiableAt hφ, P.mfderiv_eq]
    rfl
  -- Mathlib's congruence lemma inserts the (identity) cast between the two tangent spaces.
  have hloc := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E'))
  obtain ⟨Aφ, hAφ⟩ := isInvertible_mfderiv_extend hdom h.mem_domChart_source
  obtain ⟨Aψ, hAψ⟩ := isInvertible_mfderiv_extend hcod h.mem_codChart_source
  have hφs : Function.Surjective (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) x) := by
    rw [← hAφ]
    exact Aφ.surjective
  have hψi : Function.Injective (mfderiv J 𝓘(ℝ, E') (h.codChart.extend J) (f x)) := by
    rw [← hAψ]
    exact Aψ.injective
  intro v
  obtain ⟨u, hu⟩ := hP.comp hφs (mfderiv J 𝓘(ℝ, E') (h.codChart.extend J) (f x) v)
  refine ⟨u, hψi ?_⟩
  have h1 : mfderiv J 𝓘(ℝ, E') (h.codChart.extend J) (f x) (mfderiv I J f x u) =
      mfderiv I 𝓘(ℝ, E') (h.codChart.extend J ∘ f) x u := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
  have h2 : mfderiv I 𝓘(ℝ, E') (P ∘ h.domChart.extend I) x u =
      P (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) x u) := by
    rw [hcomp']
    rfl
  rw [h1, hloc, ContinuousLinearMap.comp_apply, h2]
  exact hu

end HodgeLean.Foundations.Library.Families.EhresmannFlow

namespace HodgeLean.Foundations.Library.Families.SubmersionLift

/-- **A smooth right inverse of a derivative near a point of surjectivity.** If `g : E → E'` is
`C^∞` on an open set `O`, `E'` is finite-dimensional and `fderiv ℝ g z₀` is surjective at
`z₀ ∈ O`, then for every `w : E'` there are an open `O' ⊆ O` containing `z₀` and a map `u`, `C^∞`
on `O'`, with `fderiv ℝ g z (u z) = w` for `z ∈ O'`. Vector-space step of unit E2.
Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 4, Prop. 4.1 (surjectivity of
the differential is an open condition), citation not checked against the text; Mathlib
`ContinuousLinearMap.exists_rightInverse_of_surjective`,
`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`. -/
theorem exists_contDiffOn_fderiv_apply_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {g : E → E'} {O : Set E} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {z₀ : E} (hz₀ : z₀ ∈ O)
    (hsurj : Function.Surjective (fderiv ℝ g z₀)) (w : E') :
    ∃ u : E → E, ∃ O' : Set E, O' ⊆ O ∧ IsOpen O' ∧ z₀ ∈ O' ∧ ContDiffOn ℝ ∞ u O' ∧
      ∀ z ∈ O', fderiv ℝ g z (u z) = w := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  obtain ⟨R, hR⟩ := (fderiv ℝ g z₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  -- `A z = Dg(z) ∘ R` is `C^∞` on `O` and the identity at `z₀`.
  have hdg : ContDiffOn ℝ ∞ (fderiv ℝ g) O := hg.fderiv_of_isOpen hO ENat.coe_top_add_one.le
  have hA : ContDiffOn ℝ ∞ (fun z ↦ (fderiv ℝ g z).comp R) O := hdg.clm_comp contDiffOn_const
  obtain ⟨O', hO'_def⟩ : ∃ O' : Set E,
      O' = O ∩ (fun z ↦ (fderiv ℝ g z).comp R) ⁻¹' {T : E' →L[ℝ] E' | T.IsInvertible} :=
    ⟨_, rfl⟩
  have hO'O : O' ⊆ O := by
    rw [hO'_def]
    exact Set.inter_subset_left
  have hO' : IsOpen O' := by
    rw [hO'_def]
    exact hA.continuousOn.isOpen_inter_preimage hO
      ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hinvO' : ∀ z ∈ O', ((fderiv ℝ g z).comp R).IsInvertible := fun z hz ↦ by
    rw [hO'_def] at hz
    have hz2 : z ∈ (fun z ↦ (fderiv ℝ g z).comp R) ⁻¹' {T : E' →L[ℝ] E' | T.IsInvertible} :=
      Set.mem_of_mem_inter_right hz
    exact hz2
  have hz₀' : z₀ ∈ O' := by
    rw [hO'_def]
    refine Set.mem_inter hz₀ ?_
    show ((fderiv ℝ g z₀).comp R).IsInvertible
    rw [hR]
    exact ⟨ContinuousLinearEquiv.refl ℝ E', rfl⟩
  refine ⟨fun z ↦ R (((fderiv ℝ g z).comp R).inverse w), O', hO'O, hO', hz₀', ?_, ?_⟩
  · intro z hz
    have hAz : ContDiffAt ℝ ∞ (fun z ↦ (fderiv ℝ g z).comp R) z :=
      hA.contDiffAt (hO.mem_nhds (hO'O hz))
    have hinv : ContDiffAt ℝ ∞
        (ContinuousLinearMap.inverse ∘ fun z ↦ (fderiv ℝ g z).comp R) z :=
      ContDiffAt.comp z (hinvO' z hz).contDiffAt_map_inverse hAz
    exact (R.contDiff.contDiffAt.comp z (hinv.clm_apply contDiffAt_const)).contDiffWithinAt
  · intro z hz
    exact (((hinvO' z hz).inverse_apply_eq).1 rfl).symm

end HodgeLean.Foundations.Library.Families.SubmersionLift

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Unit E2: local lift of a chart direction along a submersion.** Let `f : X → Y` be a `C^∞`
submersion of finite-dimensional boundaryless manifolds, `y : Y`, `w : E'` and `x₀ : X` with `f x₀`
in the source of the chart `extChartAt J y`. Then there are a neighbourhood `N` of `x₀` and a
section `s` of `TX`, `C^∞` on `N`, with `D(extChartAt J y ∘ f) x (s x) = w` for `x ∈ N`. Source:
Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 4, Prop. 4.1 (surjectivity of the
differential is an open condition) and Ch. 8 (smooth vector fields, local frames), citation not
checked against the text. -/
theorem exists_local_lift_of_isSubmersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
    {f : X → Y} (hf : Manifold.IsSubmersion I J ∞ f) (y : Y) (w : E') {x₀ : X}
    (hx₀ : f x₀ ∈ (extChartAt J y).source) :
    ∃ s : (x : X) → TangentSpace I x, ∃ N ∈ 𝓝 x₀,
      ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, s x⟩ : TangentBundle I X)) N ∧
      ∀ x ∈ N, mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x (s x) = w := by
  have hfs : ContMDiff I J ∞ f := hf.contMDiff
  have hpre : IsOpen (f ⁻¹' (extChartAt J y).source) :=
    (isOpen_extChartAt_source y).preimage hfs.continuous
  -- The chart representative `g` of `extChartAt J y ∘ f` and its open domain `O`.
  obtain ⟨g, hg_def⟩ : ∃ g : E → E', g = extChartAt J y ∘ f ∘ (extChartAt I x₀).symm :=
    ⟨_, rfl⟩
  obtain ⟨O, hO_def⟩ : ∃ O : Set E,
      O = (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y).source) :=
    ⟨_, rfl⟩
  have hO : IsOpen O := by
    rw [hO_def]
    exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hpre
  have hg : ContDiffOn ℝ ∞ g O := by
    have h1 : (extChartAt I x₀).source ∩ f ⁻¹' (extChartAt J y).source ⊆
        (chartAt H x₀).source := fun x hx ↦ by
      rw [← extChartAt_source (I := I)]
      exact Set.mem_of_mem_inter_left hx
    have h2 : Set.MapsTo f ((extChartAt I x₀).source ∩ f ⁻¹' (extChartAt J y).source)
        (chartAt H' y).source := fun x hx ↦ by
      rw [← extChartAt_source (I := J)]
      have hx2 : x ∈ f ⁻¹' (extChartAt J y).source := Set.mem_of_mem_inter_right hx
      exact hx2
    have h3 := ((contMDiffOn_iff_of_subset_source h1 h2).1 hfs.contMDiffOn).2
    rw [(extChartAt I x₀).image_source_inter_eq'] at h3
    rw [hg_def, hO_def]
    exact h3
  -- Chain rule: on the chart domain, `D(extChartAt J y ∘ f) = Dg ∘ D(extChartAt I x₀)`.
  have hchain : ∀ x ∈ (extChartAt I x₀).source, extChartAt I x₀ x ∈ O →
      mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x =
        (fderiv ℝ g (extChartAt I x₀ x)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x) := by
    intro x hx hxO
    have hgd : DifferentiableAt ℝ g (extChartAt I x₀ x) :=
      (hg.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)
    have hxc : x ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source (I := I)]
      exact hx
    have heq : (extChartAt J y ∘ f) =ᶠ[𝓝 x] (g ∘ extChartAt I x₀) := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with x' hx'
      rw [hg_def]
      simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx']
    exact ((hgd.hasFDerivAt.hasMFDerivAt.comp x
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt).congr_of_eventuallyEq_abuse heq).mfderiv
  -- The derivative of `g` at the base point is surjective (unit E1 and the chart derivatives).
  have hx₀S : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hz₀O : extChartAt I x₀ x₀ ∈ O := by
    rw [hO_def]
    refine Set.mem_inter (mem_extChartAt_target x₀) (Set.mem_preimage.2 (Set.mem_preimage.2 ?_))
    rw [(extChartAt I x₀).left_inv hx₀S]
    exact hx₀
  have hsurj : Function.Surjective (fderiv ℝ g (extChartAt I x₀ x₀)) := by
    have hE1 := isSubmersionAt_mfderiv_surjective (hf.isSubmersionAt x₀)
    obtain ⟨Ac, hAc⟩ := isInvertible_mfderiv_extChartAt hx₀
    have hcs : Function.Surjective (mfderiv J 𝓘(ℝ, E') (extChartAt J y) (f x₀)) := by
      rw [← hAc]
      exact Ac.surjective
    have hfx₀ : f x₀ ∈ (chartAt H' y).source := by
      rw [← extChartAt_source (I := J)]
      exact hx₀
    have hcomp : mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x₀ =
        (mfderiv J 𝓘(ℝ, E') (extChartAt J y) (f x₀)).comp (mfderiv I J f x₀) :=
      mfderiv_comp x₀ (mdifferentiableAt_extChartAt hfx₀) (hfs.mdifferentiableAt (by simp))
    intro v
    obtain ⟨v₁, hv₁⟩ := hcs v
    obtain ⟨t, ht⟩ := hE1 v₁
    refine ⟨mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ t, ?_⟩
    have h1 : mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x₀ t =
        fderiv ℝ g (extChartAt I x₀ x₀) (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ t) :=
      DFunLike.congr_fun (hchain x₀ hx₀S hz₀O) t
    have h2 : mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x₀ t =
        mfderiv J 𝓘(ℝ, E') (extChartAt J y) (f x₀) (mfderiv I J f x₀ t) :=
      DFunLike.congr_fun hcomp t
    rw [← h1, h2, ht, hv₁]
  -- The vector-space lift `u` near the base point.
  obtain ⟨u, O', hO'O, hO', hz₀O', hu, hgu⟩ :=
    SubmersionLift.exists_contDiffOn_fderiv_apply_eq hO hg hz₀O hsurj w
  -- The neighbourhood `N` of `x₀`.
  obtain ⟨N, hN_def⟩ : ∃ N : Set X, N = (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' O' :=
    ⟨_, rfl⟩
  have hNo : IsOpen N := by
    rw [hN_def]
    exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hO'
  have hNsrc : ∀ x ∈ N, x ∈ (extChartAt I x₀).source := fun x hx ↦ by
    rw [hN_def] at hx
    exact Set.mem_of_mem_inter_left hx
  have hNO' : ∀ x ∈ N, extChartAt I x₀ x ∈ O' := fun x hx ↦ by
    rw [hN_def] at hx
    have hx2 : x ∈ extChartAt I x₀ ⁻¹' O' := Set.mem_of_mem_inter_right hx
    exact hx2
  have hx₀N : x₀ ∈ N := by
    rw [hN_def]
    exact Set.mem_inter hx₀S hz₀O'
  have hbase : N ⊆ (trivializationAt E (TangentSpace I : X → Type _) x₀).baseSet := by
    intro x hx
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact hNsrc x hx
  have hNchart : N ⊆ (chartAt H x₀).source := by
    intro x hx
    rw [← extChartAt_source (I := I)]
    exact hNsrc x hx
  -- The section: `u ∘ extChartAt I x₀` read through the trivialization of `TX` at `x₀`.
  refine ⟨fun x ↦ (trivializationAt E (TangentSpace I : X → Type _) x₀).symmL ℝ x
    (u (extChartAt I x₀ x)), N, hNo.mem_nhds hx₀N, ?_, ?_⟩
  · refine (Bundle.Trivialization.contMDiffOn_section_iff
      (trivializationAt E (TangentSpace I : X → Type _) x₀) hNo hbase).2 ?_
    have hu' : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun x ↦ u (extChartAt I x₀ x)) N :=
      hu.contMDiffOn.comp ((contMDiffOn_extChartAt (x := x₀)).mono hNchart)
        (fun x hx ↦ hNO' x hx)
    refine hu'.congr fun x hx ↦ ?_
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (hbase hx),
      Bundle.Trivialization.continuousLinearMapAt_symmL _ (hbase hx)]
  · intro x hx
    have hxc : x ∈ (chartAt H x₀).source := hNchart hx
    have h1 : mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x
        ((trivializationAt E (TangentSpace I : X → Type _) x₀).symmL ℝ x
          (u (extChartAt I x₀ x))) =
        fderiv ℝ g (extChartAt I x₀ x) (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x
          ((trivializationAt E (TangentSpace I : X → Type _) x₀).symmL ℝ x
            (u (extChartAt I x₀ x)))) :=
      DFunLike.congr_fun (hchain x (hNsrc x hx) (hO'O (hNO' x hx))) _
    have h2 : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x
        ((trivializationAt E (TangentSpace I : X → Type _) x₀).symmL ℝ x
          (u (extChartAt I x₀ x))) = u (extChartAt I x₀ x) := by
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hxc]
      exact Bundle.Trivialization.continuousLinearMapAt_symmL _ (hbase hx) _
    refine h1.trans ?_
    rw [h2]
    exact hgu _ (hNO' x hx)

end HodgeLean.Foundations.Library.Families.EhresmannFlow

namespace HodgeLean.Foundations.Library.Families.SubmersionLift

/-- **Convexity of the constraint sets of unit E3.** For a continuous linear map `D`, a vector `w`
and propositions `P`, `Q`, the set of `v` with `D v = w` when `P` holds and `v = 0` when `Q` holds
is convex (an intersection of affine subspaces and `univ`). Fibrewise step of unit E3. Source: Lee,
Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 8, proof of Lemma 8.6 (extension lemma for
vector fields: affine constraints survive partitions of unity), citation not checked against the
text; Mathlib `Convex` (definition). -/
theorem convex_setOf_imp_eq_and_imp_eq_zero
    {V V' : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V'] [AddCommGroup V'] [Module ℝ V']
    (D : V →L[ℝ] V') (w : V') (P Q : Prop) :
    Convex ℝ {v : V | (P → D v = w) ∧ (Q → v = 0)} := by
  intro v₁ hv₁ v₂ hv₂ a b _ _ hab
  have h₁ : (P → D v₁ = w) ∧ (Q → v₁ = 0) := hv₁
  have h₂ : (P → D v₂ = w) ∧ (Q → v₂ = 0) := hv₂
  show (P → D (a • v₁ + b • v₂) = w) ∧ (Q → a • v₁ + b • v₂ = 0)
  refine ⟨fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, h₁.1 hP, h₂.1 hP, ← add_smul, hab, one_smul]
  · rw [h₁.2 hQ, h₂.2 hQ, smul_zero, smul_zero, add_zero]

end HodgeLean.Foundations.Library.Families.SubmersionLift

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Unit E3: global lift of a chart direction with compact support.** Let `f : X → Y` be a proper
`C^∞` submersion of finite-dimensional boundaryless manifolds, `X` Hausdorff and second countable,
`Y` Hausdorff, `y : Y`, `r > 0` with `closedBall (c y) (2r)` inside the target of
`c = extChartAt J y`, and `w : E'`. Then there is a `C^∞` vector field `V` on `X`, vanishing outside
a compact set, with `D(c ∘ f) x (V x) = w` whenever `f x` lies in the chart and `c (f x)` lies in
`ball (c y) r`. Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 8, Lemma 8.6
(extension lemma for vector fields) and Ch. 2, Thm. 2.23 (existence of partitions of unity),
citation not checked against the text; Mathlib `Mathlib/Geometry/Manifold/PartitionOfUnity.lean`
(rev fc4f59e577), `exists_contMDiffSection_forall_mem_convex_of_local`, checked against source. -/
theorem exists_lift_vectorField_of_isSubmersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SecondCountableTopology X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [T2Space Y]
    {f : X → Y} (hf : Manifold.IsSubmersion I J ∞ f) (hproper : IsProperMap f) (y : Y)
    {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (extChartAt J y y) (2 * r) ⊆ (extChartAt J y).target) (w : E') :
    ∃ V : (x : X) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle I X)) ∧
      (∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, V x = 0) ∧
      ∀ x, f x ∈ (extChartAt J y).source →
        extChartAt J y (f x) ∈ Metric.ball (extChartAt J y y) r →
        mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x (V x) = w := by
  have hfc : Continuous f := hf.contMDiff.continuous
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  have : ProperSpace E' := FiniteDimensional.proper ℝ E'
  -- Chart facts: `c.symm '' closedBall (c y) ρ` is the part of the chart over the closed ball.
  have hsymm_mem : ∀ ρ : ℝ,
      Metric.closedBall (extChartAt J y y) ρ ⊆ (extChartAt J y).target → ∀ z : Y,
      z ∈ (extChartAt J y).symm '' Metric.closedBall (extChartAt J y y) ρ →
        z ∈ (extChartAt J y).source ∧
          extChartAt J y z ∈ Metric.closedBall (extChartAt J y y) ρ := by
    rintro ρ hρ z ⟨u, hu, rfl⟩
    refine ⟨(extChartAt J y).map_target (hρ hu), ?_⟩
    rw [(extChartAt J y).right_inv (hρ hu)]
    exact hu
  have hmem_symm : ∀ ρ : ℝ, ∀ z : Y, z ∈ (extChartAt J y).source →
      extChartAt J y z ∈ Metric.closedBall (extChartAt J y y) ρ →
        z ∈ (extChartAt J y).symm '' Metric.closedBall (extChartAt J y y) ρ :=
    fun _ z hz hzb ↦ ⟨extChartAt J y z, hzb, (extChartAt J y).left_inv hz⟩
  have hcpt : ∀ ρ : ℝ, Metric.closedBall (extChartAt J y y) ρ ⊆ (extChartAt J y).target →
      IsCompact ((extChartAt J y).symm '' Metric.closedBall (extChartAt J y y) ρ) :=
    fun _ hρ ↦ (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm y).mono hρ)
  have hball_r : Metric.closedBall (extChartAt J y y) r ⊆ (extChartAt J y).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  -- `A₁`: where the lift identity is imposed (closed); `W`: where the field may be nonzero (open).
  obtain ⟨A₁, hA₁_def⟩ : ∃ A : Set X,
      A = f ⁻¹' ((extChartAt J y).symm '' Metric.closedBall (extChartAt J y y) r) := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W : Set X,
      W = f ⁻¹' ((extChartAt J y).source ∩
        extChartAt J y ⁻¹' Metric.ball (extChartAt J y y) (2 * r)) := ⟨_, rfl⟩
  have hA₁c : IsClosed A₁ := by
    rw [hA₁_def]
    exact (hcpt r hball_r).isClosed.preimage hfc
  have hWo : IsOpen W := by
    rw [hW_def]
    exact ((continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
      Metric.isOpen_ball).preimage hfc
  have hA₁W : ∀ x ∈ A₁, x ∈ W := by
    intro x hx
    rw [hA₁_def] at hx
    obtain ⟨h1, h2⟩ := hsymm_mem r hball_r (f x) hx
    rw [hW_def]
    exact ⟨h1, Metric.closedBall_subset_ball (by linarith) h2⟩
  -- Local sections: unit E2 near points of `W`, the zero section off `A₁`.
  have Hloc : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ s : (x : X) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, s x⟩ : TangentBundle I X)) U ∧
      ∀ x ∈ U, s x ∈ {v : TangentSpace I x |
        (x ∈ A₁ → mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x v = w) ∧ (x ∉ W → v = 0)} := by
    intro x₀
    by_cases hx₀ : x₀ ∈ W
    · have hx₀' : x₀ ∈ W := hx₀
      rw [hW_def] at hx₀'
      obtain ⟨s, N, hN, hsN, hsw⟩ := exists_local_lift_of_isSubmersion hf y w hx₀'.1
      refine ⟨N ∩ W, Filter.inter_mem hN (hWo.mem_nhds hx₀), s,
        hsN.mono Set.inter_subset_left, fun x hx ↦ ?_⟩
      exact ⟨fun _ ↦ hsw x hx.1, fun hxW ↦ absurd hx.2 hxW⟩
    · refine ⟨A₁ᶜ, hA₁c.isOpen_compl.mem_nhds (fun h ↦ hx₀ (hA₁W x₀ h)), fun _ ↦ 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : X → Type _)).contMDiffOn,
        fun x hx ↦ ?_⟩
      exact ⟨fun h ↦ absurd h hx, fun _ ↦ rfl⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (F_fiber := E)
    (n := (⊤ : ℕ∞)) I (TangentSpace I : X → Type _)
    (fun x ↦ {v : TangentSpace I x |
      (x ∈ A₁ → mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x v = w) ∧ (x ∉ W → v = 0)})
    (fun x ↦ SubmersionLift.convex_setOf_imp_eq_and_imp_eq_zero
      (mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x) w (x ∈ A₁) (x ∉ W))
    Hloc
  have hs' : ∀ x, (x ∈ A₁ → mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x (s x) = w) ∧
      (x ∉ W → s x = 0) := hs
  refine ⟨fun x ↦ s x, s.contMDiff,
    ⟨f ⁻¹' ((extChartAt J y).symm '' Metric.closedBall (extChartAt J y y) (2 * r)),
      hproper.isCompact_preimage (hcpt (2 * r) hball), fun x hx ↦ ?_⟩, fun x hxs hxb ↦ ?_⟩
  · refine (hs' x).2 (fun hxW ↦ hx ?_)
    rw [hW_def] at hxW
    exact hmem_symm (2 * r) (f x) hxW.1 (Metric.ball_subset_closedBall hxW.2)
  · refine (hs' x).1 ?_
    rw [hA₁_def]
    exact hmem_symm r (f x) hxs (Metric.ball_subset_closedBall hxb)

end HodgeLean.Foundations.Library.Families.EhresmannFlow

#print axioms HodgeLean.Foundations.Library.Families.EhresmannFlow.isSubmersionAt_mfderiv_surjective
#print axioms HodgeLean.Foundations.Library.Families.SubmersionLift.exists_contDiffOn_fderiv_apply_eq
#print axioms HodgeLean.Foundations.Library.Families.EhresmannFlow.exists_local_lift_of_isSubmersion
#print axioms HodgeLean.Foundations.Library.Families.SubmersionLift.convex_setOf_imp_eq_and_imp_eq_zero
#print axioms HodgeLean.Foundations.Library.Families.EhresmannFlow.exists_lift_vectorField_of_isSubmersion
