module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSurfaceFundamentalClass
public import HodgeLean.Foundations.Program.HurwitzPrymCovDegree
public import HodgeLean.Foundations.Program.HurwitzPrymCovGalois
public import HodgeLean.Foundations.Program.SchoenCycleC1FundamentalClassNaturality
public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover
public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleLocalChartTransport
public import HodgeLean.Foundations.Library.QuotientDuality.LocalPointMapComposition
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

@[expose] public section

/-! # Local orientation of a homeomorphism lifting a sphere homeomorphism through holomorphic maps

Scope. Claimed, for Riemann surfaces and the local orientation classes `b6m_surfaceLocalClass`:
`surfaceLocalClass_openEmbedding` (an open embedding whose chart expression at `x` has a nonzero complex derivative
carries the local class at `x` to the local class at its image); `surfaceLocalClass_homotopic_id` (a homeomorphism of a
compact Riemann surface homotopic to the identity carries every local class to the local class at the image);
`homologyMap_fundamentalClass_sign` (a homeomorphism of compact connected Riemann surfaces carries a fundamental class
to `±` a fundamental class); `lift_surfaceLocalClass` (if `q ∘ E = m ∘ p` with `p`, `q` injective and open with nonzero
derivative near `x`, `E x`, and `m` preserves the local class at `p x`, then `E` preserves the local class at `x`);
`cover_sheet`, `cover_mfderiv_ne_zero` (a Galois cover is injective, open and has nonzero derivative near an unramified
point) and `cover_lift_localClass` (a homeomorphism of Galois covers lifting a sphere homeomorphism that preserves local
classes and branch values preserves the local class at some point). Not claimed: any statement about a particular cover
or move. -/

noncomputable section
open CategoryTheory Topology Filter AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Foundations.Program
open scoped Manifold ContDiff
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace HodgeLean.Foundations.Program.G34Native.HolomorphicLiftOrientation

/-- A nonzero complex-linear endomorphism of `ℂ` is injective.
Source: `ContinuousLinearMap.ext_ring`. -/
theorem complexLinear_injective (T : ℂ →L[ℂ] ℂ) (hT : T ≠ 0) : Function.Injective T := by
  have h1 : T 1 ≠ 0 := by
    intro h
    apply hT
    apply ContinuousLinearMap.ext_ring
    rw [h]
    rfl
  have hT' (a : ℂ) : T a = a * T 1 := by
    have h := T.map_smul a (1 : ℂ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h
    exact h
  intro a b hab
  rw [hT' a, hT' b] at hab
  exact mul_right_cancel₀ h1 hab

set_option maxHeartbeats 400000 in
/-- An open embedding of Riemann surfaces whose chart expression at `x` has nonzero complex
derivative carries the local orientation class at `x` to the local orientation class at `f x`.
Source: `b6m_localClassOfChart_eq_of_hasFDerivAt_transition`,
`b6m_localClassOfChart_eq_of_analyticAt_transition` and
`QuotientDuality.properCycle_chart_model_local_transport`; Hatcher, Algebraic Topology (2002),
§3.3 (local orientations), citation not checked against the text. -/
theorem surfaceLocalClass_openEmbedding (R : Type) [CommRing R]
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace N] [ChartedSpace ℂ N]
    (f : M → N) (hf : IsOpenEmbedding f) (x : M) (T : ℂ →L[ℂ] ℂ) (hT : T ≠ 0)
    (hd : HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm v))) T
      (chartAt ℂ x x)) :
    relativeHomologyMap R 2 (imagePointPairMap (TopCat.ofHom ⟨f, hf.continuous⟩) hf.injective x)
      (b6m_surfaceLocalClass R x) = b6m_surfaceLocalClass R (f x) := by
  have : Nonempty M := ⟨x⟩
  let H := hf.toOpenPartialHomeomorph f
  let e := (b6m_surfaceChart (f x)).restrOpen (Set.range f) hf.isOpen_range
  have hHapp (z : M) : H z = f z := congrFun (hf.toOpenPartialHomeomorph_apply f) z
  have he : e.source ⊆ H.target := by
    intro y hy
    rw [hf.toOpenPartialHomeomorph_target]
    exact hy.2
  have hx : x ∈ H.source := by
    rw [hf.toOpenPartialHomeomorph_source]
    trivial
  have hfx : f x ∈ (b6m_surfaceChart (f x)).source := by
    simpa only [b6m_surfaceChart_source] using mem_chart_source ℂ (f x)
  have hxe' : f x ∈ e.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hfx, x, rfl⟩
  have hxe : H x ∈ e.source := by
    rw [hHapp]
    exact hxe'
  have hA : relativeHomologyMap R (2 * 1)
      (imagePointPairMap (TopCat.ofHom ⟨f, hf.continuous⟩) hf.injective x)
      (b6m_localClassOfChart R 1 (H.trans e) x ⟨hx, hxe⟩) =
      b6m_localClassOfChart R 1 e (f x) hxe' := by
    have ht (t : Fin 1 → ℂ) : f (chartModelEmbedding 1 (H.trans e) x ⟨hx, hxe⟩ t) =
        chartModelEmbedding 1 e (f x) hxe' t := by
      have h := QuotientDuality.properCycle_chart_model_local_transport 1 H e he x hx hxe t
      rw [hHapp] at h
      exact h
    have hp : chartModelEmbeddingPair 1 (H.trans e) x ⟨hx, hxe⟩ ≫
        imagePointPairMap (TopCat.ofHom ⟨f, hf.continuous⟩) hf.injective x =
        chartModelEmbeddingPair 1 e (f x) hxe' := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext z : 1
        apply Subtype.ext
        exact ht z.val
      · ext z : 1
        exact ht z
    unfold b6m_localClassOfChart
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hp]
  have hB : b6m_localClassOfChart R 1 e (f x) hxe' = b6m_surfaceLocalClass R (f x) := by
    let c := b6m_surfaceChart (f x)
    have hnhds : c.target ∈ 𝓝 (c (f x)) := c.open_target.mem_nhds (c.map_source hfx)
    have hid : (fun v ↦ v) =ᶠ[𝓝 (c (f x))] fun v ↦ c (c.symm v) := by
      filter_upwards [hnhds] with v hv
      exact (c.right_inv hv).symm
    exact b6m_localClassOfChart_eq_of_analyticAt_transition R 1 e c (f x) hxe' hfx
      (analyticAt_id.congr hid) (analyticAt_id.congr hid)
  have hC : b6m_surfaceLocalClass R x = b6m_localClassOfChart R 1 (H.trans e) x ⟨hx, hxe⟩ := by
    let Q := b6m_surfaceCoordinateEquiv
    let L : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
      Q.toContinuousLinearMap.comp (T.comp Q.symm.toContinuousLinearMap)
    have hL : Function.Injective L :=
      Q.injective.comp ((complexLinear_injective T hT).comp Q.symm.injective)
    have hd' : HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm v))) T
        (Q.symm (Q (chartAt ℂ x x))) := by
      rw [Q.symm_apply_apply]
      exact hd
    have hderiv := Q.hasFDerivAt.comp (Q (chartAt ℂ x x))
      (hd'.comp (Q (chartAt ℂ x x)) Q.symm.hasFDerivAt)
    have hx0 : x ∈ (b6m_surfaceChart x).source := by
      simpa only [b6m_surfaceChart_source] using mem_chart_source ℂ x
    apply b6m_localClassOfChart_eq_of_hasFDerivAt_transition R 1 (b6m_surfaceChart x) (H.trans e)
      x hx0 ⟨hx, hxe⟩ L hL
    apply (piHasFDerivAt_iff_normed 1 _ L _).mpr
    refine hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
    change Q (chartAt ℂ (f x) (H ((chartAt ℂ x).symm (Q.symm v)))) =
      Q (chartAt ℂ (f x) (f ((chartAt ℂ x).symm (Q.symm v))))
    rw [hHapp]
  rw [hC, hA, hB]

/-- The chart expression of a map restricted to an open subset agrees near the point with the
chart expression of the map.
Source: `TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq`. -/
theorem hasFDerivAt_chart_opens {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    (U : TopologicalSpace.Opens M) (g : M → N) (y : U) (T : ℂ →L[ℂ] ℂ)
    (hd : HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (g y.val) (g ((chartAt ℂ y.val).symm v))) T
      (chartAt ℂ y.val y.val)) :
    HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (g y.val) (g ((chartAt ℂ y).symm v).val)) T
      (chartAt ℂ y y) := by
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H := ℂ) (x := y)
  exact hd.congr_of_eventuallyEq
    (h.symm.fun_comp (fun w ↦ chartAt ℂ (g y.val) (g w)))

/-- The chart expression of a complex-differentiable map at `x` has the manifold derivative as its
derivative.
Source: `HasMFDerivAt` for the model `𝓘(ℂ, ℂ)`. -/
theorem hasFDerivAt_chart_of_mdifferentiableAt {M N : Type} [TopologicalSpace M]
    [ChartedSpace ℂ M] [TopologicalSpace N] [ChartedSpace ℂ N]
    (g : M → N) (x : M) (hg : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g x) :
    HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (g x) (g ((chartAt ℂ x).symm v)))
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g x) (chartAt ℂ x x) := by
  have h := hg.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.range_id, hasFDerivWithinAt_univ, Function.id_comp,
    Function.comp_id] at h
  exact h

/-- The identity has the identity as chart derivative.
Source: `OpenPartialHomeomorph.right_inv`. -/
theorem hasFDerivAt_chart_id {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] (x : M) :
    HasFDerivAt (fun v : ℂ ↦ chartAt ℂ x (id ((chartAt ℂ x).symm v)))
      (ContinuousLinearMap.id ℂ ℂ) (chartAt ℂ x x) := by
  apply (hasFDerivAt_id (chartAt ℂ x x)).congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with v hv
  exact (chartAt ℂ x).right_inv hv

/-- The identity of `ℂ` is a nonzero complex-linear map.
Source: evaluation at `1`. -/
theorem complexLinear_id_ne_zero : ContinuousLinearMap.id ℂ ℂ ≠ 0 := by
  intro h
  have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h
  simp only [ContinuousLinearMap.id_apply] at h1
  exact one_ne_zero h1

/-- The inclusion of an open subset carries local orientation classes to local orientation classes.
Source: `surfaceLocalClass_openEmbedding`, `hasFDerivAt_chart_opens`. -/
theorem surfaceLocalClass_opens (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]
    [ChartedSpace ℂ M] (U : TopologicalSpace.Opens M) (y : U) :
    relativeHomologyMap R 2 (imagePointPairMap
      (TopCat.ofHom ⟨Subtype.val, U.isOpen.isOpenEmbedding_subtypeVal.continuous⟩)
      U.isOpen.isOpenEmbedding_subtypeVal.injective y)
      (b6m_surfaceLocalClass R y) = b6m_surfaceLocalClass R y.val :=
  surfaceLocalClass_openEmbedding R (Subtype.val : U → M) U.isOpen.isOpenEmbedding_subtypeVal y
    (ContinuousLinearMap.id ℂ ℂ) complexLinear_id_ne_zero
    (hasFDerivAt_chart_opens U id y _ (hasFDerivAt_chart_id y.val))

/-- An injective continuous map from an open subset that sends open subsets to open subsets is an
open embedding on that subset.
Source: `Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap`. -/
theorem isOpenEmbedding_restrict {M S : Type} [TopologicalSpace M] [TopologicalSpace S]
    (p : M → S) (hp : Continuous p) (U : TopologicalSpace.Opens M) (hinj : Set.InjOn p U)
    (hopen : ∀ W ⊆ (U : Set M), IsOpen W → IsOpen (p '' W)) :
    IsOpenEmbedding (fun z : U ↦ p z.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
    (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) ?_
  intro W hW
  have h := hopen (Subtype.val '' W) (Subtype.coe_image_subset _ W)
    (U.isOpen.isOpenMap_subtype_val W hW)
  rw [Set.image_image] at h
  exact h

set_option maxHeartbeats 400000 in
/-- A homeomorphism `E` with `q ∘ E = m ∘ p` preserves the local orientation class at `x`, when `p`
near `x` and `q` near `E x` are injective, open and have nonzero complex derivative, and the sphere
homeomorphism `m` preserves the local class at `p x`. Source: `surfaceLocalClass_openEmbedding`,
`surfaceLocalClass_opens` and `b6m_surfaceLocalClass_smul_bijective`; Hatcher, Algebraic Topology
(2002), §3.3, citation not checked against the text. -/
theorem lift_surfaceLocalClass (R : Type) [CommRing R]
    {M N S : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [T2Space N] [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    (p : M → S) (q : N → S) (hp : Continuous p) (hq : Continuous q) (E : M ≃ₜ N) (m : S ≃ₜ S)
    (hcomm : ∀ z, q (E z) = m (p z))
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N) (hUV : ∀ z ∈ U, E z ∈ V)
    (hpinj : Set.InjOn p U) (hpopen : ∀ W ⊆ (U : Set M), IsOpen W → IsOpen (p '' W))
    (hqinj : Set.InjOn q V) (hqopen : ∀ W ⊆ (V : Set N), IsOpen W → IsOpen (q '' W))
    (x : M) (hx : x ∈ U) (Tp Tq : ℂ →L[ℂ] ℂ) (hTp : Tp ≠ 0) (hTq : Tq ≠ 0)
    (hdp : HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (p x) (p ((chartAt ℂ x).symm v))) Tp
      (chartAt ℂ x x))
    (hdq : HasFDerivAt (fun v : ℂ ↦ chartAt ℂ (q (E x)) (q ((chartAt ℂ (E x)).symm v))) Tq
      (chartAt ℂ (E x) (E x)))
    (hm : relativeHomologyMap R 2
      (imagePointPairMap (TopCat.ofHom ⟨m, m.continuous⟩) m.injective (p x))
      (b6m_surfaceLocalClass R (p x)) = b6m_surfaceLocalClass R (m (p x))) :
    relativeHomologyMap R 2 (imagePointPairMap (TopCat.ofHom ⟨E, E.continuous⟩) E.injective x)
      (b6m_surfaceLocalClass R x) = b6m_surfaceLocalClass R (E x) := by
  let x' : U := ⟨x, hx⟩
  let y' : V := ⟨E x, hUV x hx⟩
  have hιU := U.isOpen.isOpenEmbedding_subtypeVal
  have hιV := V.isOpen.isOpenEmbedding_subtypeVal
  have hpU := isOpenEmbedding_restrict p hp U hpinj hpopen
  have hqV := isOpenEmbedding_restrict q hq V hqinj hqopen
  let EUV : U → V := fun z ↦ ⟨E z.val, hUV z.val z.2⟩
  have hEc : Continuous EUV :=
    (E.continuous.comp continuous_subtype_val).subtype_mk (fun z ↦ hUV z.val z.2)
  have hEi : Function.Injective EUV := fun a b hab ↦
    Subtype.ext (E.injective (congrArg Subtype.val hab))
  let fE : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom ⟨EUV, hEc⟩
  let fιU : TopCat.of U ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, hιU.continuous⟩
  let fιV : TopCat.of V ⟶ TopCat.of N := TopCat.ofHom ⟨Subtype.val, hιV.continuous⟩
  let fp : TopCat.of U ⟶ TopCat.of S := TopCat.ofHom ⟨fun z ↦ p z.val, hpU.continuous⟩
  let fq : TopCat.of V ⟶ TopCat.of S := TopCat.ofHom ⟨fun z ↦ q z.val, hqV.continuous⟩
  let fM : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨E, E.continuous⟩
  let fm : TopCat.of S ⟶ TopCat.of S := TopCat.ofHom ⟨m, m.continuous⟩
  obtain ⟨σ, hσ⟩ := (b6m_surfaceLocalClass_smul_bijective R y').2
    (relativeHomologyMap R 2 (imagePointPairMap fE hEi x') (b6m_surfaceLocalClass R x'))
  change σ • b6m_surfaceLocalClass R y' = _ at hσ
  -- the local class of `U` at `x'` maps to the local class of `M` at `x`
  have hU : relativeHomologyMap R 2 (imagePointPairMap fιU hιU.injective x')
      (b6m_surfaceLocalClass R x') = b6m_surfaceLocalClass R x :=
    surfaceLocalClass_opens R U x'
  have hV : relativeHomologyMap R 2 (imagePointPairMap fιV hιV.injective y')
      (b6m_surfaceLocalClass R y') = b6m_surfaceLocalClass R (E x) :=
    surfaceLocalClass_opens R V y'
  -- `E ∘ ιU = ιV ∘ EUV`
  have hsqE : imagePointPairMap fιU hιU.injective x' ≫ imagePointPairMap fM E.injective x =
      imagePointPairMap fE hEi x' ≫ imagePointPairMap fιV hιV.injective y' := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext z <;> rfl
  have hEloc : relativeHomologyMap R 2 (imagePointPairMap fM E.injective x)
      (b6m_surfaceLocalClass R x) = σ • b6m_surfaceLocalClass R (E x) := by
    rw [← hU, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hsqE, relativeHomologyMap_comp,
      LinearMap.comp_apply, ← hσ, map_smul, hV]
  -- the two composites to the sphere
  have hq1 : relativeHomologyMap R 2 (imagePointPairMap fq hqV.injective y')
      (b6m_surfaceLocalClass R y') = b6m_surfaceLocalClass R (q (E x)) :=
    surfaceLocalClass_openEmbedding R (fun z : V ↦ q z.val) hqV y' Tq hTq
      (hasFDerivAt_chart_opens V q y' Tq hdq)
  have hp1 : relativeHomologyMap R 2 (imagePointPairMap fp hpU.injective x')
      (b6m_surfaceLocalClass R x') = b6m_surfaceLocalClass R (p x) :=
    surfaceLocalClass_openEmbedding R (fun z : U ↦ p z.val) hpU x' Tp hTp
      (hasFDerivAt_chart_opens U p x' Tp hdp)
  have hGq : ∀ hG : Function.Injective (fE ≫ fq),
      relativeHomologyMap R 2 (imagePointPairMap (fE ≫ fq) hG x')
        (b6m_surfaceLocalClass R x') = σ • b6m_surfaceLocalClass R ((fE ≫ fq) x') := by
    intro hG
    rw [← QuotientDuality.imagePointPairMap_comp fE fq hEi hqV.injective x',
      relativeHomologyMap_comp, LinearMap.comp_apply, ← hσ, map_smul]
    exact congrArg (fun c ↦ σ • c) hq1
  have hGp : relativeHomologyMap R 2 (imagePointPairMap (fp ≫ fm) (m.injective.comp hpU.injective) x')
      (b6m_surfaceLocalClass R x') = b6m_surfaceLocalClass R ((fp ≫ fm) x') := by
    rw [← QuotientDuality.imagePointPairMap_comp fp fm hpU.injective m.injective x',
      relativeHomologyMap_comp, LinearMap.comp_apply, hp1]
    exact hm
  have heq : fE ≫ fq = fp ≫ fm := by
    ext z
    exact hcomm z.val
  rw [heq] at hGq
  have h1 := (hGq (m.injective.comp hpU.injective)).symm.trans hGp
  have hσ1 : σ = 1 := by
    apply (b6m_surfaceLocalClass_smul_bijective R ((fp ≫ fm) x')).1
    change σ • _ = (1 : R) • _
    rw [one_smul]
    exact h1
  rw [hEloc, hσ1, one_smul]

/-- A homeomorphism of compact connected Riemann surfaces carries a fundamental class to `±` a
fundamental class.
Source: `b6m_absolute_topHomology_generated_by_point_generators`; Hatcher, Algebraic Topology
(2002), §3.3 (Theorem 3.26), citation not checked against the text. -/
theorem homologyMap_fundamentalClass_sign
    {C D : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [TopologicalSpace D] [ChartedSpace ℂ D] [T2Space D] [CompactSpace D]
    [ConnectedSpace D] (E : C ≃ₜ D)
    (wC : Homology ℤ (TopCat.of C) 2)
    (hwC : ∀ x : C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of D) 2)
    (hwD : ∀ y : D, (relativeHomologyProjection ℤ (pointComplementPair y) 2).hom wD =
      b6m_surfaceLocalClass ℤ y) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      homologyMap ℤ 2 (TopCat.ofHom ⟨E, E.continuous⟩) wC = ε • wD := by
  have hC := b6m_absolute_topHomology_generated_by_point_generators ℤ (E := ℂ)
    Complex.finrank_real_complex wC (fun x ↦ by
      rw [hwC x]
      exact b6m_surfaceLocalClass_smul_bijective ℤ x)
  have hD := b6m_absolute_topHomology_generated_by_point_generators ℤ (E := ℂ)
    Complex.finrank_real_complex wD (fun y ↦ by
      rw [hwD y]
      exact b6m_surfaceLocalClass_smul_bijective ℤ y)
  let F : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
    (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let e : TopCat.of C ≅ TopCat.of D := TopCat.isoOfHomeo E
  have hb : Function.Bijective (F.map e.hom) :=
    (ConcreteCategory.isIso_iff_bijective (F.map e.hom)).mp inferInstance
  let f := homologyMap ℤ 2 (TopCat.ofHom ⟨E, E.continuous⟩)
  have hf : Function.Surjective f := hb.2
  obtain ⟨ε, hε⟩ := hD.2 (f wC)
  obtain ⟨v, hv⟩ := hf wD
  obtain ⟨r, hr⟩ := hC.2 v
  beta_reduce at hε hr
  have hε' : ε • wD = f wC := (int_smul_eq_zsmul (ModuleCat.isModule _) ε wD).symm.trans hε
  have hr' : r • wC = v := (int_smul_eq_zsmul (ModuleCat.isModule _) r wC).symm.trans hr
  have hz : (r * ε) • wD = (1 : ℤ) • wD := by
    rw [mul_smul, hε', ← map_zsmul, hr', hv, one_smul]
  have hmul : r * ε = 1 := by
    apply hD.1
    beta_reduce
    exact (int_smul_eq_zsmul (ModuleCat.isModule _) (r * ε) wD).trans
      (hz.trans (int_smul_eq_zsmul (ModuleCat.isModule _) (1 : ℤ) wD).symm)
  exact ⟨ε, Int.isUnit_iff.mp (.of_mul_eq_one r (by rwa [mul_comm])), hε'.symm⟩

/-- A homeomorphism of a compact Riemann surface homotopic to the identity carries the local
orientation class at every point to the local orientation class at its image.
Source: Hatcher, Algebraic Topology (2002), §2.1 (homotopy invariance) and §3.3 (local
orientations), citation not checked against the text; `b6m_surface_absoluteOrientation`. -/
theorem surfaceLocalClass_homotopic_id
    {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [T2Space C] [CompactSpace C] [IsManifold 𝓘(ℂ, ℂ) 1 C]
    (m : C ≃ₜ C) (hh : ContinuousMap.Homotopic (ContinuousMap.id C) ⟨m, m.continuous⟩) (y : C) :
    relativeHomologyMap ℤ 2 (imagePointPairMap (TopCat.ofHom ⟨m, m.continuous⟩) m.injective y)
      (b6m_surfaceLocalClass ℤ y) = b6m_surfaceLocalClass ℤ (m y) := by
  obtain ⟨w, hw⟩ := b6m_surface_absoluteOrientation ℤ (C := C)
  obtain ⟨H⟩ := hh
  let f : TopCat.of C ⟶ TopCat.of C := TopCat.ofHom ⟨m, m.continuous⟩
  have hmap : homologyMap ℤ 2 f = homologyMap ℤ 2 (𝟙 (TopCat.of C)) :=
    (congrArg ModuleCat.Hom.hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := 𝟙 (TopCat.of C)) (g := f) H (ModuleCat.of ℤ ℤ) 2)).symm
  have hn := s2e_c1_relative_homology_projection_naturality ℤ
    (imagePointPairMap f m.injective y) 2 w
  change relativeHomologyMap ℤ 2 (imagePointPairMap f m.injective y)
      ((relativeHomologyProjection ℤ (pointComplementPair y) 2).hom w) =
    (relativeHomologyProjection ℤ (pointComplementPair (m y)) 2).hom
      (homologyMap ℤ 2 f w) at hn
  rw [hw y, hmap, homologyMap_id, LinearMap.id_apply, hw (m y)] at hn
  exact hn

/-- A Galois cover has nonzero derivative at a point over an unbranched value.
Source: `b4cov_ramIndex_galois`, `b4cov_ramIndex_eq_one_iff` and
`GaloisCurveCover.unramified_elsewhere` (copied from the private
`OrientedTentLift.cover_derivative_ne_zero`). -/
theorem cover_mfderiv_ne_zero {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (x : D.C) (hx : D.map x ∉ Set.range D.branch) :
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) D.map x ≠ 0 := by
  apply (b4cov_ramIndex_eq_one_iff D.map D.holomorphic_map x).mp
  rw [b4cov_ramIndex_galois (Module.finrank_self ℂ) (Module.finrank_self ℂ)
    D.holomorphic_action D.map D.holomorphic_map D.galois x, D.unramified_elsewhere x hx]
  simp

set_option maxHeartbeats 400000 in
/-- A Galois cover is injective and open on a neighbourhood of a point over an unbranched value.
Source: `GaloisCurveCover.puncturedMap_isQuotientCoveringMap` and
`IsCoveringMap.isLocalHomeomorph`. -/
theorem cover_sheet {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (x : D.C) (hx : D.map x ∉ Set.range D.branch) :
    ∃ U : TopologicalSpace.Opens D.C, x ∈ U ∧ Set.InjOn D.map U ∧
      ∀ W ⊆ (U : Set D.C), IsOpen W → IsOpen (D.map '' W) := by
  have hbase : IsOpen D.puncturedBase := (Set.finite_range D.branch).isClosed.isOpen_compl
  have hsurf : IsOpen (D.map ⁻¹' D.puncturedBase) := hbase.preimage D.holomorphic_map.continuous
  obtain ⟨φ, hxφ, hφ⟩ :=
    D.puncturedMap_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph ⟨x, hx⟩
  have hval (a : D.puncturedSurface) : (φ a).val = D.map a.val := by
    rw [← hφ]
    rfl
  refine ⟨⟨Subtype.val '' φ.source, hsurf.isOpenMap_subtype_val _ φ.open_source⟩,
    ⟨⟨x, hx⟩, hxφ, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h : φ a = φ b := Subtype.ext ((hval a).trans (hab.trans (hval b).symm))
    exact congrArg Subtype.val (φ.injOn ha hb h)
  · intro W hW hWo
    let W' : Set D.puncturedSurface := Subtype.val ⁻¹' W ∩ φ.source
    have hW' : IsOpen W' := (hWo.preimage continuous_subtype_val).inter φ.open_source
    have himg : D.map '' W = Subtype.val '' (φ '' W') := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨a, ha, rfl⟩ := hW hz
        exact ⟨φ a, ⟨a, ⟨hz, ha⟩, rfl⟩, hval a⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a.val, ha.1, (hval a).symm⟩
    rw [himg]
    exact hbase.isOpenMap_subtype_val _ (φ.isOpen_image_of_subset_source hW' Set.inter_subset_right)

set_option maxHeartbeats 400000 in
/-- A homeomorphism of Galois covers lifting a sphere homeomorphism `m` that preserves the local
orientation classes and carries unbranched values to unbranched values preserves the local
orientation class at some point (any point over an unbranched value).
Source: `lift_surfaceLocalClass`, `cover_sheet`, `cover_mfderiv_ne_zero` and
`hasFDerivAt_chart_of_mdifferentiableAt`. -/
theorem cover_lift_localClass {G : Type} [Group G] [Finite G] {r : ℕ}
    (F K : GaloisCurveCover G r) (E : F.C ≃ₜ K.C) (m : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hcomm : ∀ z, K.map (E z) = m (F.map z))
    (hbr : ∀ y, y ∉ Set.range F.branch → m y ∉ Set.range K.branch)
    (hm : ∀ y, relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨m, m.continuous⟩) m.injective y)
      (b6m_surfaceLocalClass ℤ y) = b6m_surfaceLocalClass ℤ (m y)) :
    ∃ x₀ : F.C, relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨E, E.continuous⟩) E.injective x₀)
      (b6m_surfaceLocalClass ℤ x₀) = b6m_surfaceLocalClass ℤ (E x₀) := by
  have : Infinite (OnePoint ℂ) := Infinite.of_injective ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective
  obtain ⟨y, hy⟩ := (Set.finite_range F.branch).infinite_compl.nonempty
  obtain ⟨x, rfl⟩ := F.surjective y
  have hEx : K.map (E x) ∉ Set.range K.branch := by
    rw [hcomm]
    exact hbr _ hy
  obtain ⟨U, hxU, hpinj, hpopen⟩ := cover_sheet F x hy
  obtain ⟨V, hEV, hqinj, hqopen⟩ := cover_sheet K (E x) hEx
  let W : TopologicalSpace.Opens F.C := ⟨E ⁻¹' V, V.isOpen.preimage E.continuous⟩
  have hsub : ((U ⊓ W : TopologicalSpace.Opens F.C) : Set F.C) ⊆ U := fun z hz ↦ hz.1
  exact ⟨x, lift_surfaceLocalClass ℤ F.map K.map F.holomorphic_map.continuous
    K.holomorphic_map.continuous E m hcomm (U ⊓ W) V (fun z hz ↦ hz.2) (hpinj.mono hsub)
    (fun S hS hSo ↦ hpopen S (hS.trans hsub) hSo) hqinj hqopen x ⟨hxU, hEV⟩ _ _
    (cover_mfderiv_ne_zero F x hy) (cover_mfderiv_ne_zero K (E x) hEx)
    (hasFDerivAt_chart_of_mdifferentiableAt _ x (F.holomorphic_map.mdifferentiableAt (by simp)))
    (hasFDerivAt_chart_of_mdifferentiableAt _ (E x)
      (K.holomorphic_map.mdifferentiableAt (by simp)))
    (hm _)⟩

#print axioms surfaceLocalClass_openEmbedding
#print axioms lift_surfaceLocalClass
#print axioms homologyMap_fundamentalClass_sign
#print axioms surfaceLocalClass_homotopic_id
#print axioms cover_sheet
#print axioms cover_lift_localClass

end HodgeLean.Foundations.Program.G34Native.HolomorphicLiftOrientation
