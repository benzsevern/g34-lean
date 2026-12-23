module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.RelativeTorusFibre
public import HodgeLean.Foundations.Analytic.Analytification
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import all Mathlib.Geometry.Manifold.Submersion

/-! # Localizing H-mod U1 (a′) to an affine chart of constant dimension

The step (a′) `relTorus_totalProj_locallyTrivial` asks for local triviality of
`Point.map (relTorus_totalProj M A) : A(ℂ) → M(ℂ)` for `M` only smooth over `ℂ`. Ehresmann's theorem
(a) needs Hausdorff, second countable manifolds with one model space on each side, which `M(ℂ)` need
not be (a non-separated `M`, or components of different dimension). This file moves the question to
an affine open `V ⊆ M` around `σ` on which `M` and `A ×_M V` are smooth over `ℂ` of constant relative
dimension, and assembles (a′) from three inputs taken as hypotheses
(`relTorus_totalProj_locallyTrivial_of_steps`):
- (a) Ehresmann's theorem in the real-manifold form of `ehresmann_locallyTrivial`, at the models
  `𝓘(ℝ, Fin m → ℂ)`;
- (S) `Manifold.IsSubmersion` for `Point.map` of a smooth morphism, real-manifold form;
- (L) local constancy of the relative dimension of `A → M` near `σ`.
Finished here, without those inputs:
- `locallyTrivial_of_isOpenEmbedding`: local triviality moves along a pullback square of open
  embeddings (Mathlib `Bundle.Trivialization.homeomorphComp`, `compHomeomorph`, `codExtend`,
  `domExtend`);
- `isManifold_real_of_complex`: a holomorphic manifold is a real `C^∞` manifold on the same charts;
- `isSubmersionOfComplement_real_of_complex`: a holomorphic submersion (Mathlib
  `Manifold.IsSubmersionOfComplement F 𝓘(ℂ, E) 𝓘(ℂ, E') ω`) is a real `C^∞` submersion with the same
  complement, through `mem_maximalAtlas_real_of_complex` (holomorphic charts are real `C^∞` charts).
  Mathlib's `Submersion.lean` does not expose `IsSubmersionOfComplement` and has no pointwise
  constructor, so this file reads it through `import all`;
- `exists_affineOpen_relDim`: a smooth complex scheme is smooth of a single relative dimension on an
  affine open inside any given open around a point (upstream `Smooth.exists_affine_isStandardSmooth`,
  `smoothOfRelativeDimension_affineOpen_of_isStandardSmooth`);
- `relTorus_affineChart`: the affine chart, from (L);
- `relTorus_chartProj_surjective`, `relTorus_locallyTrivial_of_open`: the square
  `(A ×_M V)(ℂ) → A(ℂ)` over `V(ℂ) → M(ℂ)` (`ComplexPointsPullback.isEmbedding_pairMap`,
  `pairMap_surjective`, upstream `ComplexPoint.isOpenEmbedding_map_open`).
Implication from (a), (S) and (L); nothing is claimed about markings of cohomology. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped ContDiff Manifold
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLocalization

/-- **Local triviality along a pullback square of open embeddings.** Let `jB : B' → B` be an open
embedding and `jP : P' → P` a map with `p ∘ jP = jB ∘ p'` such that `z ↦ (jP z, p' z)` is an
embedding onto the fibre product `{(a, v) | p a = jB v}` (every such pair is hit). If `p'` is
locally trivial at `b'` with a nonempty fibre, then `p` is locally trivial at `jB b'`. Source:
Mathlib `Bundle.Trivialization.homeomorphComp`, `Bundle.Trivialization.compHomeomorph`,
`Bundle.Trivialization.codExtend`, `Bundle.Trivialization.domExtend`; Husemoller, Fibre Bundles, 3rd
ed. (1994), Ch. 2, §5 (restriction of a bundle to an open subset; citation not checked against the
text). -/
theorem locallyTrivial_of_isOpenEmbedding {B B' P P' : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace P] [TopologicalSpace P'] (p : P → B) (p' : P' → B')
    (jB : B' → B) (jP : P' → P) (hp : Continuous p) (hjB : IsOpenEmbedding jB)
    (hpair : IsEmbedding fun z ↦ (jP z, p' z)) (hcomm : ∀ z, p (jP z) = jB (p' z))
    (hlift : ∀ a v, p a = jB v → ∃ z, jP z = a ∧ p' z = v) (b' : B') (hne : ∃ z, p' z = b')
    (he' : ∃ e : Bundle.Trivialization (p' ⁻¹' {b'}) p', b' ∈ e.baseSet) (b : B)
    (hb : jB b' = b) :
    ∃ e : Bundle.Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet := by
  subst hb
  obtain ⟨e', hb'⟩ := he'
  obtain ⟨z₀, hz₀⟩ := hne
  let S : Set P := p ⁻¹' Set.range jB
  have hS : IsOpen S := hjB.isOpen_range.preimage hp
  let hB : B' ≃ₜ Set.range jB := hjB.toIsEmbedding.toHomeomorph
  let u : P' → S := fun z ↦ ⟨jP z, ⟨p' z, (hcomm z).symm⟩⟩
  have hjP : Continuous jP := continuous_fst.comp hpair.continuous
  have hu : Continuous u := hjP.subtype_mk _
  let G : S → P × B' := fun x ↦ (x.1, hB.symm ⟨p x.1, x.2⟩)
  have hG : Continuous G := continuous_subtype_val.prodMk
    (hB.symm.continuous.comp ((hp.comp continuous_subtype_val).subtype_mk _))
  have hGu : G ∘ u = fun z ↦ (jP z, p' z) := by
    funext z
    refine Prod.ext rfl ?_
    have h : (⟨p (jP z), ⟨p' z, (hcomm z).symm⟩⟩ : Set.range jB) =
        ⟨jB (p' z), Set.mem_range_self _⟩ := Subtype.ext (hcomm z)
    change hB.symm ⟨p (jP z), ⟨p' z, (hcomm z).symm⟩⟩ = p' z
    rw [h]
    exact hjB.toIsEmbedding.toHomeomorph_symm_apply (p' z)
  have hind : IsInducing u := IsInducing.of_comp hu hG (by rw [hGu]; exact hpair.toIsInducing)
  have hinj : Function.Injective u := fun z z' h ↦ by
    have h1 : jP z = jP z' := congrArg Subtype.val h
    have h2 : p' z = p' z' := hjB.toIsEmbedding.injective (by rw [← hcomm, ← hcomm, h1])
    exact hpair.injective (Prod.ext h1 h2)
  have hsurj : Function.Surjective u := fun x ↦ by
    obtain ⟨v, hv⟩ := x.2
    obtain ⟨z, hz, -⟩ := hlift x.1 v hv.symm
    exact ⟨z, Subtype.ext hz⟩
  let hP : P' ≃ₜ S := (Equiv.ofBijective u ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hind
  have hD : (hB ∘ p') ∘ hP.symm = fun x : S ↦ (⟨p x.1, x.2⟩ : Set.range jB) := by
    funext x
    obtain ⟨z, rfl⟩ := hP.surjective x
    apply Subtype.ext
    change jB (p' (hP.symm (hP z))) = p (jP z)
    rw [hP.symm_apply_apply]
    exact (hcomm z).symm
  have key : ∀ f : S → Set.range jB, f = (hB ∘ p') ∘ hP.symm →
      ∃ e : Bundle.Trivialization (p' ⁻¹' {b'}) f,
        (⟨jB b', Set.mem_range_self b'⟩ : Set.range jB) ∈ e.baseSet := by
    rintro f rfl
    refine ⟨(e'.homeomorphComp hB).compHomeomorph hP.symm, ?_⟩
    change hB.symm ⟨jB b', Set.mem_range_self b'⟩ ∈ e'.baseSet
    rw [hjB.toIsEmbedding.toHomeomorph_symm_apply]
    exact hb'
  obtain ⟨e₂, he₂⟩ := key _ hD.symm
  let e₃ : Bundle.Trivialization (p' ⁻¹' {b'}) (fun x : S ↦ p x.1) :=
    e₂.codExtend hjB.isOpen_range ⟨jB b', Set.mem_range_self b'⟩
  have : Nonempty (P → p' ⁻¹' {b'}) := ⟨fun _ ↦ ⟨z₀, hz₀⟩⟩
  let e₄ : Bundle.Trivialization (p' ⁻¹' {b'}) p := Bundle.Trivialization.domExtend hS e₃
  have hb₄ : jB b' ∈ e₄.baseSet := ⟨⟨jB b', Set.mem_range_self b'⟩, he₂, rfl⟩
  exact ⟨e₄.transFiberHomeomorph (e₄.preimageSingletonHomeomorph hb₄).symm, hb₄⟩

/-- **Holomorphic manifolds are real `C^∞` manifolds.** A charted space over a complex normed space
`E` whose transition maps are holomorphic (`IsManifold 𝓘(ℂ, E) ω`) is a real `C^∞` manifold on the
same charts, with `E` regarded as a real normed space.
Source: Mathlib `ContDiffOn.restrict_scalars`, `isManifold_of_contDiffOn`; Huybrechts, Complex
Geometry (2005), §1.1 (a holomorphic map is real smooth; citation not checked against the text). -/
theorem isManifold_real_of_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] : IsManifold 𝓘(ℝ, E) ∞ M := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ M fun e e' he he' ↦ ?_
  have h : ContDiffOn ℂ ω (𝓘(ℂ, E) ∘ (e.symm ≫ₕ e') ∘ 𝓘(ℂ, E).symm)
      (𝓘(ℂ, E).symm ⁻¹' (e.symm ≫ₕ e').source ∩ Set.range 𝓘(ℂ, E)) :=
    (mem_groupoid_of_pregroupoid.1
      (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, E)) he he')).1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    Set.preimage_id, Set.range_id, Set.inter_univ] at h ⊢
  exact (h.restrict_scalars ℝ).of_le le_top

/-- **Holomorphic transition maps are real `C^∞` transition maps.** A partial homeomorphism of a
complex normed space `E` in the holomorphic groupoid lies in the real `C^∞` groupoid.
Source: Mathlib `ContDiffOn.restrict_scalars`, `mem_groupoid_of_pregroupoid`. -/
theorem mem_contDiffGroupoid_real_of_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {e : OpenPartialHomeomorph E E}
    (he : e ∈ contDiffGroupoid ω 𝓘(ℂ, E)) : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
  have h₁ : ContDiffOn ℂ ω (𝓘(ℂ, E) ∘ e ∘ 𝓘(ℂ, E).symm)
      (𝓘(ℂ, E).symm ⁻¹' e.source ∩ Set.range 𝓘(ℂ, E)) := (mem_groupoid_of_pregroupoid.1 he).1
  have h₂ : ContDiffOn ℂ ω (𝓘(ℂ, E) ∘ e.symm ∘ 𝓘(ℂ, E).symm)
      (𝓘(ℂ, E).symm ⁻¹' e.target ∩ Set.range 𝓘(ℂ, E)) := (mem_groupoid_of_pregroupoid.1 he).2
  refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
  · show ContDiffOn ℝ ∞ (𝓘(ℝ, E) ∘ e ∘ 𝓘(ℝ, E).symm)
      (𝓘(ℝ, E).symm ⁻¹' e.source ∩ Set.range 𝓘(ℝ, E))
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
      Set.preimage_id, Set.range_id, Set.inter_univ] at h₁ ⊢
    exact (h₁.restrict_scalars ℝ).of_le le_top
  · show ContDiffOn ℝ ∞ (𝓘(ℝ, E) ∘ e.symm ∘ 𝓘(ℝ, E).symm)
      (𝓘(ℝ, E).symm ⁻¹' e.target ∩ Set.range 𝓘(ℝ, E))
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
      Set.preimage_id, Set.range_id, Set.inter_univ] at h₂ ⊢
    exact (h₂.restrict_scalars ℝ).of_le le_top

/-- **Holomorphic charts are real `C^∞` charts.** A chart in the maximal holomorphic atlas of a
charted space over a complex normed space lies in its maximal real `C^∞` atlas.
Source: `mem_contDiffGroupoid_real_of_complex`; Mathlib `mem_maximalAtlas_iff`. -/
theorem mem_maximalAtlas_real_of_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
  have h := _root_.mem_maximalAtlas_iff.1 (IsManifold.mem_maximalAtlas_iff.1 he)
  exact IsManifold.mem_maximalAtlas_iff.2 (_root_.mem_maximalAtlas_iff.2 fun e' he' ↦
    ⟨mem_contDiffGroupoid_real_of_complex (h e' he').1,
      mem_contDiffGroupoid_real_of_complex (h e' he').2⟩)

/-- **Holomorphic submersions are real submersions, at a point.** If `f` is a holomorphic
submersion at `x` with complement `F` (local normal form `(u, v) ↦ u` in holomorphic charts, through
a `ℂ`-linear `E ≃ E' × F`), it is a real `C^∞` submersion at `x` with the same charts and complement.
Source: `mem_maximalAtlas_real_of_complex`; Mathlib `Manifold.IsSubmersionAtOfComplement.mk_of_charts`,
`LinearEquiv.restrictScalars`. -/
theorem isSubmersionAtOfComplement_real_of_complex {E E' F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E'] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N] {f : M → N} {x : M}
    (h : Manifold.IsSubmersionAtOfComplement F 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) :
    Manifold.IsSubmersionAtOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x := by
  let e : E ≃L[ℝ] (E' × F) :=
    { toLinearEquiv := h.equiv.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := h.equiv.continuous
      continuous_invFun := h.equiv.symm.continuous }
  exact Manifold.IsSubmersionAtOfComplement.mk_of_charts e h.domChart h.codChart
    h.mem_domChart_source h.mem_codChart_source
    (mem_maximalAtlas_real_of_complex h.domChart_mem_maximalAtlas)
    (mem_maximalAtlas_real_of_complex h.codChart_mem_maximalAtlas)
    h.source_subset_preimage_source (fun y hy ↦ h.writtenInCharts hy)

/-- **Holomorphic submersions are real submersions.** A holomorphic submersion with complement `F`
(Mathlib `Manifold.IsSubmersionOfComplement F 𝓘(ℂ, E) 𝓘(ℂ, E') ω`) is a real `C^∞` submersion with
complement `F`.
Source: Huybrechts, Complex Geometry (2005), §1.1 (a holomorphic submersion is a real submersion;
citation not checked against the text); `isSubmersionAtOfComplement_real_of_complex`. -/
theorem isSubmersionOfComplement_real_of_complex {E E' F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E'] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N] {f : M → N}
    (h : Manifold.IsSubmersionOfComplement F 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) :
    Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f :=
  fun x ↦ isSubmersionAtOfComplement_real_of_complex (h.isSubmersionAt x)

/-- **Affine charts of constant relative dimension.** For `M` smooth over `ℂ`, an open `W ⊆ M` and a
complex point `σ` over `W`, there is an affine open `V ≤ W` with `σ` over `V` such that `V → Spec ℂ`
is smooth of a single relative dimension `n`.
Source: HodgeConjecture `Smooth.exists_affine_isStandardSmooth`,
`isStandardSmoothOfRelativeDimension_appLE_basicOpen`,
`smoothOfRelativeDimension_affineOpen_of_isStandardSmooth` (at `2ead713`); Mathlib
`IsAffineOpen.exists_basicOpen_le`. -/
theorem exists_affineOpen_relDim (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom]
    (W : M.left.Opens) (σ : ComplexPoint M) (hσ : σ ∈ Point.overOpen W) :
    ∃ (V : M.left.Opens) (n : ℕ), IsAffineOpen V ∧ V ≤ W ∧ σ ∈ Point.overOpen V ∧
      SmoothOfRelativeDimension n (V.ι ≫ M.hom) := by
  obtain ⟨V₀, hV₀, hx, hs⟩ := Smooth.exists_affine_isStandardSmooth M.hom σ.underlying
  obtain ⟨n, hn⟩ := RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs
  obtain ⟨r, hrW, hxr⟩ := hV₀.exists_basicOpen_le (⟨σ.underlying, hσ⟩ : W) hx
  exact ⟨M.left.basicOpen r, n, hV₀.basicOpen r, hrW, hxr,
    smoothOfRelativeDimension_affineOpen_of_isStandardSmooth M.hom (hV₀.basicOpen r)
      (isStandardSmoothOfRelativeDimension_appLE_basicOpen M.hom hV₀ r hn)⟩

/-- **The affine chart for (a′).** Given (L) at `σ` (an open `W` over which `A → M` is smooth of
relative dimension `r`, stably under shrinking), there is an affine open `V` with `σ` over `V` on
which `V → Spec ℂ` and `A ×_M V → Spec ℂ` are smooth of single relative dimensions `n` and `m`.
Source: `exists_affineOpen_relDim`; Mathlib `smoothOfRelativeDimension_comp`. -/
theorem relTorus_affineChart (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom]
    (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
    (hL : ∃ (W : M.left.Opens) (r : ℕ), σ ∈ Point.overOpen W ∧
      ∀ V : M.left.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd A.total.hom V.ι)) :
    ∃ (V : M.left.Opens) (n m : ℕ), IsAffineOpen V ∧ σ ∈ Point.overOpen V ∧
      SmoothOfRelativeDimension n (V.ι ≫ M.hom) ∧
      SmoothOfRelativeDimension m (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) := by
  obtain ⟨W, r, hσW, hr⟩ := hL
  obtain ⟨V, n, hV, hVW, hσV, hn⟩ := exists_affineOpen_relDim M W σ hσW
  have := hr V hVW
  exact ⟨V, n, r + n, hV, hσV, hn,
    smoothOfRelativeDimension_comp r n (pullback.snd A.total.hom V.ι) (V.ι ≫ M.hom)⟩

/-- **Surjectivity on the chart.** For an open `V ⊆ M`, the map of complex points of
`A ×_M V → V` is surjective, from `relTorus_totalProj_surjective` and the fibre-product description
of `(A ×_M V)(ℂ)`.
Source: `relTorus_totalProj_surjective`, `ComplexPointsPullback.pairMap_surjective`. -/
theorem relTorus_chartProj_surjective (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (V : M.left.Opens) :
    Function.Surjective (Point.map (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
      Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom))) := by
  intro v
  obtain ⟨a, ha⟩ := relTorus_totalProj_surjective M A
    (Point.map (Over.homMk V.ι rfl : Over.mk (V.ι ≫ M.hom) ⟶ Over.mk M.hom) v)
  obtain ⟨z, hz⟩ := ComplexPointsPullback.pairMap_surjective A.total.hom V.ι M.hom (a, v) ha
  exact ⟨z, congrArg Prod.snd hz⟩

/-- **(a′) from the chart.** If the map of complex points of `A ×_M V → V` is locally trivial, for
an open `V ⊆ M` with `σ` over `V`, then `A(ℂ) → M(ℂ)` is locally trivial at `σ`.
Source: `locallyTrivial_of_isOpenEmbedding`; `ComplexPointsPullback.isEmbedding_pairMap`,
`ComplexPointsPullback.pairMap_mem`, `ComplexPointsPullback.pairMap_surjective`; HodgeConjecture
`ComplexPoint.isOpenEmbedding_map_open`, `ComplexPoint.openEquiv` (at `2ead713`). -/
theorem relTorus_locallyTrivial_of_open (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (V : M.left.Opens) (σ : ComplexPoint M)
    (hσ : σ ∈ Point.overOpen V)
    (hloc : ∀ σ' : ComplexPoint (Over.mk (V.ι ≫ M.hom)),
      ∃ e : Bundle.Trivialization
          (Point.map (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
            Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)) ⁻¹'
              {σ'})
          (Point.map (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
            Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom))),
        σ' ∈ e.baseSet) :
    ∃ e : Bundle.Trivialization (Point.map (relTorus_totalProj M A) ⁻¹' {σ})
        (Point.map (relTorus_totalProj M A)), σ ∈ e.baseSet := by
  have hjσ : Point.map (ComplexPoint.openInclusion M V) (ComplexPoint.asOpenPoint M V σ hσ) = σ :=
    congrArg Subtype.val ((ComplexPoint.openEquiv M V).right_inv ⟨σ, hσ⟩)
  have hlift : ∀ (a : ComplexPoint (Over.mk (A.total.hom ≫ M.hom)))
      (v : ComplexPoint (Over.mk (V.ι ≫ M.hom))),
      Point.map (relTorus_totalProj M A) a =
        Point.map (Over.homMk V.ι rfl : Over.mk (V.ι ≫ M.hom) ⟶ Over.mk M.hom) v →
      ∃ z, Point.map (Over.homMk (pullback.fst A.total.hom V.ι)
          (FlatFamilyFibreClassProps.pullbackFst_over A.total.hom V.ι M.hom) :
            Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶
              Over.mk (A.total.hom ≫ M.hom)) z = a ∧
        Point.map (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
          Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)) z = v := by
    intro a v h
    obtain ⟨z, hz⟩ := ComplexPointsPullback.pairMap_surjective A.total.hom V.ι M.hom (a, v) h
    exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  exact locallyTrivial_of_isOpenEmbedding (Point.map (relTorus_totalProj M A))
    (Point.map (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
      Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)))
    (Point.map (Over.homMk V.ι rfl : Over.mk (V.ι ≫ M.hom) ⟶ Over.mk M.hom))
    (Point.map (Over.homMk (pullback.fst A.total.hom V.ι)
      (FlatFamilyFibreClassProps.pullbackFst_over A.total.hom V.ι M.hom) :
        Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (A.total.hom ≫ M.hom)))
    (Point.continuous_map _) (ComplexPoint.isOpenEmbedding_map_open M V)
    (ComplexPointsPullback.isEmbedding_pairMap A.total.hom V.ι M.hom)
    (ComplexPointsPullback.pairMap_mem A.total.hom V.ι M.hom) hlift
    (ComplexPoint.asOpenPoint M V σ hσ)
    (relTorus_chartProj_surjective M A V _) (hloc _) σ hjσ

/-- **(a′) from (a), (S) and (L).** Let `hEhr` be Ehresmann's theorem (a) at the models
`𝓘(ℝ, Fin m → ℂ)`, `hS` the submersion statement (S) for `Point.map` of a smooth morphism between
complex schemes smooth of relative dimensions `m` and `n`, and `hL` the local constancy (L) of the
relative dimension of `A → M` near `σ`. Then `A(ℂ) → M(ℂ)` is locally trivial at `σ`: on the affine
chart of `relTorus_affineChart`, `(A ×_M V)(ℂ) → V(ℂ)` is a proper (`f4_isProperMap_of_isProper`)
surjective (`relTorus_chartProj_surjective`) submersion (`hS`) of Hausdorff (`f4_t2Space`), second
countable (`f4_secondCountable`) real manifolds (`isManifold_real_of_complex` on the upstream
charts), so (a) applies, and `relTorus_locallyTrivial_of_open` moves the trivialization to
`A(ℂ) → M(ℂ)`. Source: `relTorus_affineChart`, `relTorus_locallyTrivial_of_open`; Voisin, Hodge
Theory and Complex Algebraic Geometry I, 2002 edition, §9.1.1, Theorem 9.3 (citation not checked
against the text). -/
theorem relTorus_totalProj_locallyTrivial_of_steps (M : Over (Spec (CommRingCat.of ℂ)))
    [Smooth M.hom] (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
    (hEhr : ∀ (m n : ℕ) (X Y : Type) [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
      [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X]
      [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
      [T2Space Y] [SecondCountableTopology Y] (f : X → Y),
      Manifold.IsSubmersion 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ f → IsProperMap f →
        Function.Surjective f → ∀ y, ∃ e : Bundle.Trivialization (f ⁻¹' {y}) f, y ∈ e.baseSet)
    (hS : ∀ (X Y : Over (Spec (CommRingCat.of ℂ))) (m n : ℕ) [SmoothOfRelativeDimension m X.hom]
      [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y) [Smooth f.left],
      Manifold.IsSubmersion 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (Point.map f))
    (hL : ∃ (W : M.left.Opens) (r : ℕ), σ ∈ Point.overOpen W ∧
      ∀ V : M.left.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd A.total.hom V.ι)) :
    ∃ e : Bundle.Trivialization (Point.map (relTorus_totalProj M A) ⁻¹' {σ})
        (Point.map (relTorus_totalProj M A)), σ ∈ e.baseSet := by
  obtain ⟨V, n, m, hV, hσ, hn, hm⟩ := relTorus_affineChart M A σ hL
  refine relTorus_locallyTrivial_of_open M A V σ hσ fun σ' ↦ ?_
  have : IsAffine V.toScheme := hV
  have := A.smooth
  have := A.proper
  have : SmoothOfRelativeDimension n (Over.mk (V.ι ≫ M.hom)).hom := hn
  have : SmoothOfRelativeDimension m
      (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom)).hom := hm
  have : LocallyOfFiniteType (Over.mk (V.ι ≫ M.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ M.hom))
  have : QuasiCompact (Over.mk (V.ι ≫ M.hom)).hom :=
    inferInstanceAs (QuasiCompact (V.ι ≫ M.hom))
  have : IsSeparated (Over.mk (V.ι ≫ M.hom)).hom :=
    inferInstanceAs (IsSeparated (V.ι ≫ M.hom))
  have : LocallyOfFiniteType (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom))
  have : QuasiCompact (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom)).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom))
  have : IsSeparated (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom)).hom :=
    inferInstanceAs (IsSeparated (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom))
  have : IsProper (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
      Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)).left :=
    inferInstanceAs (IsProper (pullback.snd A.total.hom V.ι))
  have : Smooth (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
      Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)).left :=
    inferInstanceAs (Smooth (pullback.snd A.total.hom V.ι))
  have := HodgeLean.Foundations.Analytic.f4_t2Space (Over.mk (V.ι ≫ M.hom))
  have := HodgeLean.Foundations.Analytic.f4_secondCountable (Over.mk (V.ι ≫ M.hom))
  have := HodgeLean.Foundations.Analytic.f4_t2Space
    (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom))
  have := HodgeLean.Foundations.Analytic.f4_secondCountable
    (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom))
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (ComplexPoint (Over.mk (V.ι ≫ M.hom))) :=
    isManifold_real_of_complex _
  have : IsManifold 𝓘(ℝ, Fin m → ℂ) ∞
      (ComplexPoint (Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom))) :=
    isManifold_real_of_complex _
  exact hEhr m n _ _ _
    (hS _ _ m n (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
      Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)))
    (HodgeLean.Foundations.Analytic.f4_isProperMap_of_isProper
      (Over.homMk (pullback.snd A.total.hom V.ι) rfl :
        Over.mk (pullback.snd A.total.hom V.ι ≫ V.ι ≫ M.hom) ⟶ Over.mk (V.ι ≫ M.hom)))
    (relTorus_chartProj_surjective M A V) σ'

end HodgeLean.Foundations.Library.Families.RelativeTorusLocalization

#print axioms HodgeLean.Foundations.Library.Families.RelativeTorusLocalization.locallyTrivial_of_isOpenEmbedding
#print axioms HodgeLean.Foundations.Library.Families.RelativeTorusLocalization.isManifold_real_of_complex
#print axioms HodgeLean.Foundations.Library.Families.RelativeTorusLocalization.isSubmersionOfComplement_real_of_complex
#print axioms HodgeLean.Foundations.Library.Families.RelativeTorusLocalization.exists_affineOpen_relDim
#print axioms HodgeLean.Foundations.Library.Families.RelativeTorusLocalization.relTorus_locallyTrivial_of_open
#print axioms HodgeLean.Foundations.Library.Families.RelativeTorusLocalization.relTorus_totalProj_locallyTrivial_of_steps
