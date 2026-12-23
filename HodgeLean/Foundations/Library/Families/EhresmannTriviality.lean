module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.EhresmannTrivialityProofs
public import HodgeLean.Foundations.Library.Families.BundleTriviality

@[expose] public section

/-! # Ehresmann's theorem and bundles over contractible bases (H-mod unit U1, split)

One-step statements behind `relTorus_pullback_trivialization`
(`Library/Families/RelativeTorusTrivialization.lean`), in Mathlib's vocabulary: a map
`proj : Z → T` is locally trivial when every `t` lies in the base set of a
`Bundle.Trivialization` of `proj` with fibre `proj ⁻¹' {t}`.
- (a) `ehresmann_locallyTrivial`: a proper surjective `C^∞` submersion between Hausdorff, second
  countable, boundaryless finite-dimensional real manifolds (Mathlib `IsManifold`,
  `Manifold.IsSubmersion`) is locally trivial. The core
  `EhresmannFlow.exists_preimageHomeomorph_of_isSubmersion_of_isProperMap` (`EhresmannCore`, flows of
  lifted chart directions over a chart box of the base) gives `f ⁻¹' U ≃ₜ U × f ⁻¹' {y}` over an open
  `U ∋ y`, and `EhresmannFlow.exists_trivialization_of_preimageHomeomorph`
  (`TrivializationOfHomeomorph`) turns it into a trivialization with base set `U`.
- (a′) `relTorus_totalProj_locallyTrivial`: for a relative abelian scheme `A` over a smooth `M` over
  `ℂ`, the projection `A(ℂ) → M(ℂ)` on complex points is locally trivial.
  `RelativeTorusLocalization.relTorus_totalProj_locallyTrivial_of_steps` (finished) gives it from (a),
  (S) and (L) on an affine chart `V ∋ σ` of constant relative dimension, with properness, Hausdorffness
  and second countability of the chart from `f4_isProperMap_of_isProper`, `f4_t2Space`,
  `f4_secondCountable`, the real manifold structure from the upstream holomorphic charts
  (`RelativeTorusLocalization.isManifold_real_of_complex`), and surjectivity from
  `relTorus_totalProj_surjective`.
- (S) `complexPoint_map_isSubmersion`: for a smooth morphism `f : X ⟶ Y` of complex schemes smooth of
  relative dimensions `m` and `n`, `Point.map f` is a `C^∞` submersion between the real manifolds
  `X(ℂ)`, `Y(ℂ)` on the upstream charts (Mathlib `Manifold.IsSubmersion` at `𝓘(ℝ, Fin m → ℂ)`,
  `𝓘(ℝ, Fin n → ℂ)`). It is `RelativeTorusLocalization.isSubmersionOfComplement_real_of_complex`
  (finished) applied to (S_ℂ).
- (S_ℂ) `complexPoint_map_isSubmersion_holomorphic`: the same map is a holomorphic submersion with
  complement `Fin (m - n) → ℂ` (Mathlib `Manifold.IsSubmersionOfComplement` at `𝓘(ℂ, Fin m → ℂ)`,
  `𝓘(ℂ, Fin n → ℂ)`, smoothness `ω`).
  `ComplexPointSubmersion.complexPoint_map_isSubmersion_holomorphic_of_mfderiv_surjective` (finished)
  gives it from holomorphy of `Point.map f` (`HodgeLean.Adapters.spec_contMDiff_pointMap`), the
  holomorphic submersion theorem
  (`HolomorphicSubmersion.isSubmersionAtOfComplement_fin_of_surjective_mfderiv`, finished) and (S_ℂ.d).
- (S_ℂ.d) `complexPoint_mfderiv_surjective`: the differential `mfderiv (Point.map f) x` on the upstream
  charts is surjective at every complex point `x`.
  `ComplexPointTangent.complexPoint_mfderiv_surjective_of_chartDerivative` (finished) gives it from
  (S_ℂ.d.1) and the lifting of point derivations along smooth morphisms
  (`PointDerivationLift.exists_lift_of_smooth`, finished, from Mathlib's formal smoothness).
- (S_ℂ.d.1) `complexPoint_pointDerivation_eq_chartDerivative`: every point derivation at a complex
  point `x` on the sections over an affine open `W ∋ x` (additive, zero on the constants, Leibniz
  rule at `x`) is the derivative at `x`, read in the upstream chart at `x`, in some direction
  `v : Fin m → ℂ`. `PointDerivationChart.pointDerivation_eq_chartDerivative`
  (finished; uniqueness of infinitesimal lifts over the formally unramified étale coordinate map,
  Mathlib `Algebra.FormallyUnramified.ext`).
- (L) `relTorus_localDimension`: the relative dimension of `A → M` is constant near any complex
  point `σ`: `A ×_M V → V` is smooth of one relative dimension `r` for every open `V` inside some
  open `W` over which `σ` lies. `RelativeDimensionLocus.relTorus_exists_open_relDim` (finished).
- (b₁) `bundle_unitInterval_trivial`: a locally trivial map onto `B × [0, 1]`, `B` paracompact
  Hausdorff, is the product of `[0, 1]` with its part over `t = 0` (homotopy invariance). From two
  steps: (b₁.i) `bundle_unitInterval_tube` (the product form over `U × [0, 1]` for small
  open `U`, compactness of `[0, 1]`; body `BundleTube.tube_of_locallyTrivial`) and (b₁.ii)
  `bundle_unitInterval_glue` (gluing the tubes over paracompact `B` along a partition of unity;
  body `BundleGlue.exists_homeomorph_of_tubes`).
- (b) `bundle_trivial_of_contractible`: a locally trivial map onto a contractible paracompact
  Hausdorff space is trivial, with fibre the fibre over any base point. From (b₁) and a
  contraction of `B` (`BundleTriviality.trivial_of_homotopy`). Normalized form
  `bundle_trivial_of_contractible_normalized` (identity on the slice over `b₀`), from (b) and
  `BundleTriviality.normalize_trivial`.
The assembly (c) is `relTorus_pullback_trivialization_of_steps` (`RelativeTorusFibre.lean`).
Implication from Ehresmann's theorem and the homotopy invariance of bundles; nothing is claimed
about markings of cohomology. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- **(a) Ehresmann's fibration theorem.** A proper surjective `C^∞` submersion between Hausdorff,
second countable, boundaryless finite-dimensional real manifolds is locally trivial: every `y` has
an open neighbourhood over which `f` is homeomorphic to the product with `f ⁻¹' {y}`. Source:
Voisin, Hodge Theory and Complex Algebraic Geometry I, 2002 edition, §9.1.1, Theorem 9.3
(Ehresmann's theorem; citation not checked against the text, numbering not checked against the
text). -/
theorem ehresmann_locallyTrivial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SecondCountableTopology X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
    [T2Space Y] [SecondCountableTopology Y]
    (f : X → Y) (hf : Manifold.IsSubmersion I J ∞ f) (hproper : IsProperMap f)
    (hsurj : Function.Surjective f) (y : Y) :
    ∃ e : Bundle.Trivialization (f ⁻¹' {y}) f, y ∈ e.baseSet :=
  ehresmann_locallyTrivial_aux I J f hf hproper hsurj y

example (f : ℝ → ℝ) (hf : Manifold.IsSubmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hproper : IsProperMap f) (hsurj : Function.Surjective f) (y : ℝ) :
    ∃ e : Bundle.Trivialization (f ⁻¹' {y}) f, y ∈ e.baseSet :=
  ehresmann_locallyTrivial 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f hf hproper hsurj y

/-- **(a′) Ehresmann at a relative abelian scheme.** For a relative abelian scheme `A` over a smooth
`M` over `ℂ`, the projection `A(ℂ) → M(ℂ)` of complex points is locally trivial with fibre
`A(ℂ) ∩ pr⁻¹(σ)` at `σ`. It is (a) applied to the proper smooth morphism `A → M` over affine opens of
`M` of constant dimension (`RelativeTorusLocalization.relTorus_totalProj_locallyTrivial_of_steps`);
the inputs that application needs, (S) and (L), are listed in the module docstring. Source:
Voisin, Hodge Theory and Complex Algebraic Geometry I, 2002 edition, §9.1.1, Theorem 9.3 (citation
not checked against the text); Serre, Géométrie algébrique et géométrie analytique, Ann. Inst.
Fourier 6 (1956), §2, Prop. 2 (a smooth variety over `ℂ` is a complex manifold; citation not checked
against the text). -/
theorem relTorus_totalProj_locallyTrivial (M : Over (Spec (CommRingCat.of ℂ)))
    [Smooth M.hom] (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M) :
    ∃ e : Bundle.Trivialization (Point.map (relTorus_totalProj M A) ⁻¹' {σ})
        (Point.map (relTorus_totalProj M A)), σ ∈ e.baseSet :=
  relTorus_totalProj_locallyTrivial_aux M A σ

example (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) :
    ∃ U : Set (ComplexPoint M), IsOpen U ∧ σ ∈ U := by
  obtain ⟨e, he⟩ := relTorus_totalProj_locallyTrivial M A σ
  exact ⟨e.baseSet, e.open_baseSet, he⟩

/-- **(S) Smooth morphisms give submersions on complex points, real-manifold form.** For complex
schemes `X`, `Y` smooth of relative dimensions `m` and `n` and a smooth morphism `f : X ⟶ Y`, the
map `Point.map f : X(ℂ) → Y(ℂ)` is a `C^∞` submersion (Mathlib `Manifold.IsSubmersion`, local normal
form `(u, v) ↦ u` in charts) for the real manifold structures on the upstream holomorphic charts
`ChartedSpace (Fin m → ℂ) (ComplexPoint X)`, `Fin m → ℂ` regarded as a real normed space. Source:
SGA 1, Exposé XII, Proposition 3.1 (`f` smooth implies `f^an` smooth, that is, a holomorphic
submersion; citation not checked against the text); Huybrechts, Complex Geometry (2005), §1.1
(holomorphic implicit function theorem; citation not checked against the text). -/
theorem complexPoint_map_isSubmersion {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    [Smooth f.left] :
    Manifold.IsSubmersion 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (Point.map f) :=
  complexPoint_map_isSubmersion_aux m n f

example {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ) [SmoothOfRelativeDimension m X.hom]
    [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y) [Smooth f.left] :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (Point.map f) :=
  (complexPoint_map_isSubmersion m n f).contMDiff

/-- **(S_ℂ.d) The differential of the map of complex points of a smooth morphism is surjective.**
For complex schemes `X`, `Y` smooth of relative dimensions `m` and `n`, a smooth morphism
`f : X ⟶ Y` and a complex point `x` of `X`, the differential `mfderiv (Point.map f) x` from the
tangent space of `X(ℂ)` at `x` to that of `Y(ℂ)` at `f x`, for the upstream holomorphic charts, is
surjective. In an étale chart it is the Jacobian of `f` in the coordinates; for smooth `f` the map
`f^*Ω_Y → Ω_X` is injective with locally free cokernel `Ω_{X/Y}` of rank `m - n`, so its dual on
tangent spaces at `x` is surjective. Source: Hartshorne, Algebraic Geometry (1977), III, Proposition
10.4 (smooth morphisms and differentials; citation not checked against the text); SGA 1, Exposé XII,
Proposition 3.1 (`f` smooth implies `f^an` smooth; citation not checked against the text). -/
theorem complexPoint_mfderiv_surjective {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    [Smooth f.left] (x : ComplexPoint X) :
    Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) (Point.map f) x) :=
  complexPoint_mfderiv_surjective_aux m n f x

example {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ) [SmoothOfRelativeDimension m X.hom]
    [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y) [Smooth f.left] (x : ComplexPoint X)
    (v : TangentSpace 𝓘(ℂ, Fin n → ℂ) (Point.map f x)) :
    ∃ u : TangentSpace 𝓘(ℂ, Fin m → ℂ) x,
      mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) (Point.map f) x u = v :=
  complexPoint_mfderiv_surjective m n f x v

/-- **(S_ℂ.d.1) Algebraic tangent vectors are chart tangent vectors.** For a complex scheme `X`
smooth of relative dimension `m`, a complex point `x`, an affine open `W` with `x` over `W` and a
point derivation `δ` at `x` on `Γ(X, W)` (additive, zero on the constants `c ∈ ℂ`, and
`δ (a * b) = a(x) δ b + b(x) δ a`), there is `v : Fin m → ℂ` such that for every section `g` over
`W`, `δ g` is the derivative at `x` in direction `v` of `g` read in the upstream chart at `x`. The
point derivations at `x` form the Zariski tangent space `(𝔪ₓ/𝔪ₓ²)^*`, of dimension `m` since `X` is
smooth of relative dimension `m`; chart derivatives give an injective linear map from `ℂ^m` into it,
because the chart coordinates are regular functions near `x`. Source: Hartshorne, Algebraic Geometry
(1977), II, Exercise 2.8 (tangent vectors at a point and `k[ε]`-points; citation not checked against
the text); Serre, Géométrie algébrique et géométrie analytique, Ann. Inst. Fourier 6 (1956), §2,
Prop. 2 (a smooth variety over `ℂ` is a complex manifold; citation not checked against the text). -/
theorem complexPoint_pointDerivation_eq_chartDerivative {X : Over (Spec (CommRingCat.of ℂ))}
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (x : ComplexPoint X) (W : X.left.Opens)
    (hW : IsAffineOpen W) (hx : x ∈ Point.overOpen W) (δ : Γ(X.left, W) →+ ℂ)
    (hconst : ∀ c : ℂ,
      δ (X.hom.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0)
    (hmul : ∀ a b, δ (a * b) = Point.evaluate W a x * δ b + Point.evaluate W b x * δ a) :
    ∃ v : Fin m → ℂ, ∀ g : Γ(X.left, W),
      fderiv ℂ (fun u ↦ Point.evaluate W g ((ComplexPoint.localChart X m x).symm u))
        (ComplexPoint.localChart X m x x) v = δ g :=
  complexPoint_pointDerivation_eq_chartDerivative_aux m x W hW hx δ hconst hmul

example {X : Over (Spec (CommRingCat.of ℂ))} (m : ℕ) [SmoothOfRelativeDimension m X.hom]
    (x : ComplexPoint X) (W : X.left.Opens) (hW : IsAffineOpen W) (hx : x ∈ Point.overOpen W) :
    ∃ v : Fin m → ℂ, ∀ g : Γ(X.left, W),
      fderiv ℂ (fun u ↦ Point.evaluate W g ((ComplexPoint.localChart X m x).symm u))
        (ComplexPoint.localChart X m x x) v = (0 : Γ(X.left, W) →+ ℂ) g :=
  complexPoint_pointDerivation_eq_chartDerivative m x W hW hx 0 (fun _ ↦ rfl)
    (fun _ _ ↦ by simp)

/-- **(S_ℂ) Smooth morphisms give holomorphic submersions on complex points.** For complex schemes
`X`, `Y` smooth of relative dimensions `m` and `n` and a smooth morphism `f : X ⟶ Y`, the map
`Point.map f : X(ℂ) → Y(ℂ)` is a holomorphic submersion with complement `Fin (m - n) → ℂ`: around
each point there are charts in the maximal holomorphic atlases of the upstream charts
`ChartedSpace (Fin m → ℂ) (ComplexPoint X)` in which `Point.map f` reads `(u, v) ↦ u` through a
`ℂ`-linear `(Fin m → ℂ) ≃ (Fin n → ℂ) × (Fin (m - n) → ℂ)`. The relative dimension of `f` is `m - n`
at every point of `X`, since `0 → f^*Ω_Y → Ω_X → Ω_{X/Y} → 0` is exact for smooth `f`. Source: SGA
1, Exposé XII, Proposition 3.1 (`f` smooth implies `f^an` smooth; citation not checked against the
text); Hartshorne, Algebraic Geometry (1977), III, Proposition 10.4 (smooth morphisms and
differentials; citation not checked against the text); Huybrechts, Complex Geometry (2005), §1.1
(holomorphic implicit function theorem; citation not checked against the text). -/
theorem complexPoint_map_isSubmersion_holomorphic {X Y : Over (Spec (CommRingCat.of ℂ))}
    (m n : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    [Smooth f.left] :
    Manifold.IsSubmersionOfComplement (Fin (m - n) → ℂ) 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Point.map f) :=
  complexPoint_map_isSubmersion_holomorphic_aux m n f

example {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ) [SmoothOfRelativeDimension m X.hom]
    [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y) [Smooth f.left] (x : ComplexPoint X) :
    Manifold.IsSubmersionAtOfComplement (Fin (m - n) → ℂ) 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Point.map f) x :=
  (complexPoint_map_isSubmersion_holomorphic m n f).isSubmersionAt x

/-- **(L) Local constancy of the relative dimension of an abelian scheme.** For a relative abelian
scheme `A` over `M` (with `M` over `ℂ`) and a complex point `σ` of `M`, there are an open `W ⊆ M`
with `σ` over `W` and `r : ℕ` such that `A ×_M V → V` is smooth of relative dimension `r` for every
open `V ⊆ W`. The relative dimension of the smooth morphism `A → M` is locally constant on `A` and
constant on each (geometrically integral) fibre; its locus away from `dim A_σ` is closed, and its
image in `M` is closed by properness and misses `σ`. Source: Grothendieck, EGA IV₄ (1967),
Proposition 17.10.2 (the relative dimension of a smooth morphism is locally constant on the source;
citation not checked against the text); Mumford, Abelian Varieties (1970), §6 (abelian schemes;
citation not checked against the text). -/
theorem relTorus_localDimension (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M) :
    ∃ (W : M.left.Opens) (r : ℕ), σ ∈ Point.overOpen W ∧
      ∀ V : M.left.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd A.total.hom V.ι) :=
  relTorus_localDimension_aux M A σ

example (M : Over (Spec (CommRingCat.of ℂ))) (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) : ∃ W : M.left.Opens, σ ∈ Point.overOpen W := by
  obtain ⟨W, -, hW, -⟩ := relTorus_localDimension M A σ
  exact ⟨W, hW⟩

/-- **(b₁.i) Tubes over `B × [0, 1]`.** For a locally trivial `pr : Z → B × [0, 1]`, every `b : B`
has an open neighbourhood `U` such that the part of `Z` over `U × [0, 1]` is homeomorphic over
`U × [0, 1]` to `[0, 1]` times its part over `U × {0}`. No condition on `B`: by compactness of
`[0, 1]` there are `U ∋ b` and `0 = t₀ < … < tₙ = 1` with `pr` trivial over each `U × [tᵢ, tᵢ₊₁]`,
and the slab trivializations are glued along `U × {tᵢ}`. Source: Husemoller, Fibre Bundles, 3rd ed.
(1994), Ch. 4, §9, proof of Theorem 9.9 (the local step over `U × [0, 1]`; citation not checked
against the text, numbering not checked against the text). -/
theorem bundle_unitInterval_tube {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    (pr : Z → B × unitInterval)
    (hloc : ∀ x, ∃ e : Bundle.Trivialization (pr ⁻¹' {x}) pr, x ∈ e.baseSet) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ Φ : unitInterval × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U},
        ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) :=
  bundle_unitInterval_tube_aux pr hloc b

/-- **(b₁.ii) Gluing tubes over a paracompact base.** Let `pr : Z → B × [0, 1]` be continuous, `B`
paracompact Hausdorff, and let every `b` have an open `U ∋ b` over which `Z` is `[0, 1]` times its
part over `U × {0}` (the conclusion of `bundle_unitInterval_tube`). Then `Z` is homeomorphic over
`B × [0, 1]` to `[0, 1]` times its part over `t = 0`: a locally finite partition of unity `(φⱼ)`
subordinate to the tubes gives maps `B × [0, 1] → B × [0, 1]` moving time from `φ₁ + … + φⱼ₋₁` to
`φ₁ + … + φⱼ` inside the `j`-th tube, and their locally finite composite is the required
homeomorphism. Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, §9, proof of Theorem 9.9
(composition over a numerable cover; citation not checked against the text, numbering not checked
against the text). -/
theorem bundle_unitInterval_glue {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [ParacompactSpace B] [T2Space B] (pr : Z → B × unitInterval) (hpr : Continuous pr)
    (htube : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ Φ : unitInterval × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U},
        ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) :
    ∃ Φ : unitInterval × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z,
      ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) :=
  bundle_unitInterval_glue_aux pr hpr htube

/-- **(b₁) Bundles over `B × [0, 1]`.** A locally trivial map `pr : Z → B × [0, 1]` over a
paracompact Hausdorff `B` is homeomorphic over `B × [0, 1]` to the product of `[0, 1]` with its part
over `t = 0`. Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 4, Theorem 9.9 (homotopy
invariance of numerable bundles over `B × [0, 1]`; citation not checked against the text), with
structure group the homeomorphisms of the fibre as in Steenrod, The Topology of Fibre Bundles
(1951), §11, Theorem 11.3 (citation not checked against the text); a paracompact Hausdorff `B` makes
`B × [0, 1]` paracompact Hausdorff, so every open cover is numerable. -/
theorem bundle_unitInterval_trivial {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [ParacompactSpace B] [T2Space B] (pr : Z → B × unitInterval)
    (hloc : ∀ x, ∃ e : Bundle.Trivialization (pr ⁻¹' {x}) pr, x ∈ e.baseSet) :
    ∃ Φ : unitInterval × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z,
      ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) :=
  bundle_unitInterval_trivial_aux pr hloc

example {Z : Type*} [TopologicalSpace Z] (pr : Z → Unit × unitInterval)
    (hloc : ∀ x, ∃ e : Bundle.Trivialization (pr ⁻¹' {x}) pr, x ∈ e.baseSet) :
    Nonempty (unitInterval × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z) := by
  obtain ⟨Φ, -⟩ := bundle_unitInterval_trivial pr hloc
  exact ⟨Φ⟩

/-- **(b) Bundles over a contractible base are trivial.** A locally trivial map onto a contractible
paracompact Hausdorff space `B` is homeomorphic over `B` to the product of `B` with its fibre over
any base point `b₀`. From (b₁) along a contraction of `B` (`BundleTriviality.trivial_of_homotopy`),
then moved to `b₀` through the slice over `b₀`. Source: Husemoller, Fibre Bundles, 3rd ed. (1994),
Ch. 4, Corollary 10.3 (bundles over contractible paracompact spaces are trivial; citation not
checked against the text); `bundle_unitInterval_trivial`. -/
theorem bundle_trivial_of_contractible {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [ContractibleSpace B] [ParacompactSpace B] [T2Space B] (pr : Z → B)
    (hloc : ∀ b, ∃ e : Bundle.Trivialization (pr ⁻¹' {b}) pr, b ∈ e.baseSet) (b₀ : B) :
    ∃ Φ : B × pr ⁻¹' {b₀} ≃ₜ Z, ∀ b y, pr (Φ (b, y)) = b := by
  obtain ⟨y, ⟨G⟩⟩ := id_nullhomotopic B
  obtain ⟨Φy, hΦy⟩ := BundleTriviality.trivial_of_homotopy pr hloc y (fun p ↦ G (p.2, p.1))
    (G.continuous.comp (continuous_snd.prodMk continuous_fst)) (fun b ↦ G.apply_zero b)
    (fun b ↦ G.apply_one b) (fun hI ↦ bundle_unitInterval_trivial _ hI)
  let s := BundleTriviality.sliceHomeomorph pr Φy hΦy b₀
  exact ⟨((Homeomorph.refl B).prodCongr s.symm).trans Φy, fun b v ↦ hΦy b _⟩

/-- **(b), normalized at the base point.** Under the hypotheses of (b), the trivialization can be
chosen to be the identity on the slice over `b₀`.
Source: `bundle_trivial_of_contractible`, `BundleTriviality.normalize_trivial`; Husemoller,
Fibre Bundles, 3rd ed. (1994), Ch. 4, Corollary 10.3 (citation not checked against the text). -/
theorem bundle_trivial_of_contractible_normalized {B Z : Type*} [TopologicalSpace B]
    [TopologicalSpace Z] [ContractibleSpace B] [ParacompactSpace B] [T2Space B] (pr : Z → B)
    (hloc : ∀ b, ∃ e : Bundle.Trivialization (pr ⁻¹' {b}) pr, b ∈ e.baseSet) (b₀ : B) :
    ∃ Φ : B × pr ⁻¹' {b₀} ≃ₜ Z, (∀ b y, pr (Φ (b, y)) = b) ∧ ∀ y, Φ (b₀, y) = y := by
  obtain ⟨Φ₀, hΦ₀⟩ := bundle_trivial_of_contractible pr hloc b₀
  exact BundleTriviality.normalize_trivial pr b₀ Φ₀ hΦ₀

end HodgeLean.Foundations.Library.Families
