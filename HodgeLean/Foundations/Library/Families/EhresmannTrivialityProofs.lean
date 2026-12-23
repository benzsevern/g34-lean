module
-- shake: keep-all

public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.UnitInterval
public import HodgeLean.Foundations.Library.Families.BundleTube
public import HodgeLean.Foundations.Library.Families.BundleGlue
public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusLocalization
public import HodgeLean.Foundations.Library.Families.RelativeDimensionLocus
public import HodgeLean.Foundations.Library.Families.ComplexPointSubmersion
public import HodgeLean.Foundations.Library.Families.ComplexPointTangent
public import HodgeLean.Foundations.Library.Families.PointDerivationChart
public import HodgeLean.Foundations.Library.Families.EhresmannCore
public import HodgeLean.Foundations.Library.Families.TrivializationOfHomeomorph

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

theorem ehresmann_locallyTrivial_aux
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
    ∃ e : Bundle.Trivialization (f ⁻¹' {y}) f, y ∈ e.baseSet := by
  obtain ⟨U, hU, hy, Φ, hΦ⟩ :=
    EhresmannFlow.exists_preimageHomeomorph_of_isSubmersion_of_isProperMap I J f hf hproper y
  obtain ⟨x, hx⟩ := hsurj y
  have : Nonempty (f ⁻¹' {y}) := ⟨⟨x, hx⟩⟩
  obtain ⟨e, he⟩ := EhresmannFlow.exists_trivialization_of_preimageHomeomorph f
    hf.contMDiff.continuous hU Φ hΦ hy
  exact ⟨e, he ▸ hy⟩

theorem complexPoint_pointDerivation_eq_chartDerivative_aux {X : Over (Spec (CommRingCat.of ℂ))}
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (x : ComplexPoint X) (W : X.left.Opens)
    (hW : IsAffineOpen W) (hx : x ∈ Point.overOpen W) (δ : Γ(X.left, W) →+ ℂ)
    (hconst : ∀ c : ℂ,
      δ (X.hom.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0)
    (hmul : ∀ a b, δ (a * b) = Point.evaluate W a x * δ b + Point.evaluate W b x * δ a) :
    ∃ v : Fin m → ℂ, ∀ g : Γ(X.left, W),
      fderiv ℂ (fun u ↦ Point.evaluate W g ((ComplexPoint.localChart X m x).symm u))
        (ComplexPoint.localChart X m x x) v = δ g :=
  PointDerivationChart.pointDerivation_eq_chartDerivative m x W hW hx δ hconst hmul

theorem complexPoint_mfderiv_surjective_aux {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    [Smooth f.left] (x : ComplexPoint X) :
    Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) (Point.map f) x) :=
  ComplexPointTangent.complexPoint_mfderiv_surjective_of_chartDerivative m n f x
    (fun W hW hx δ hconst hmul ↦
      complexPoint_pointDerivation_eq_chartDerivative_aux m x W hW hx δ hconst hmul)

theorem complexPoint_map_isSubmersion_holomorphic_aux {X Y : Over (Spec (CommRingCat.of ℂ))}
    (m n : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    [Smooth f.left] :
    Manifold.IsSubmersionOfComplement (Fin (m - n) → ℂ) 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Point.map f) :=
  ComplexPointSubmersion.complexPoint_map_isSubmersion_holomorphic_of_mfderiv_surjective m n f
    (complexPoint_mfderiv_surjective_aux m n f)

theorem complexPoint_map_isSubmersion_aux {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    [Smooth f.left] :
    Manifold.IsSubmersion 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (Point.map f) :=
  (RelativeTorusLocalization.isSubmersionOfComplement_real_of_complex
    (complexPoint_map_isSubmersion_holomorphic_aux m n f)).isSubmersion

theorem relTorus_localDimension_aux (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M) :
    ∃ (W : M.left.Opens) (r : ℕ), σ ∈ Point.overOpen W ∧
      ∀ V : M.left.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd A.total.hom V.ι) :=
  RelativeDimensionLocus.relTorus_exists_open_relDim M A σ

theorem relTorus_totalProj_locallyTrivial_aux (M : Over (Spec (CommRingCat.of ℂ)))
    [Smooth M.hom] (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M) :
    ∃ e : Bundle.Trivialization (Point.map (relTorus_totalProj M A) ⁻¹' {σ})
        (Point.map (relTorus_totalProj M A)), σ ∈ e.baseSet :=
  RelativeTorusLocalization.relTorus_totalProj_locallyTrivial_of_steps M A σ
    (fun m n _ _ _ _ _ _ _ _ _ _ _ _ f hf hp hs y ↦
      ehresmann_locallyTrivial_aux 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) f hf hp hs y)
    (fun _ _ m n _ _ f _ ↦ complexPoint_map_isSubmersion_aux m n f)
    (relTorus_localDimension_aux M A σ)

theorem bundle_unitInterval_tube_aux {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    (pr : Z → B × unitInterval)
    (hloc : ∀ x, ∃ e : Bundle.Trivialization (pr ⁻¹' {x}) pr, x ∈ e.baseSet) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ Φ : unitInterval × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U},
        ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) := by
  have hpr : Continuous pr := continuous_iff_continuousAt.2 fun z ↦ by
    obtain ⟨e, he⟩ := hloc (pr z)
    exact e.continuousAt_proj (e.mem_source.2 he)
  obtain ⟨U, hU, hb, hT⟩ := BundleTube.tube_of_locallyTrivial pr hpr hloc b
  exact ⟨U, hU, hb, BundleTube.exists_homeomorph_of_tubeUpTo_one pr hpr hT⟩

theorem bundle_unitInterval_glue_aux {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [ParacompactSpace B] [T2Space B] (pr : Z → B × unitInterval) (hpr : Continuous pr)
    (htube : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ Φ : unitInterval × {z : Z // (pr z).1 ∈ U ∧ (pr z).2 = 0} ≃ₜ {z : Z // (pr z).1 ∈ U},
        ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t)) :
    ∃ Φ : unitInterval × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z,
      ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) :=
  BundleGlue.exists_homeomorph_of_tubes pr hpr htube

theorem bundle_unitInterval_trivial_aux {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [ParacompactSpace B] [T2Space B] (pr : Z → B × unitInterval)
    (hloc : ∀ x, ∃ e : Bundle.Trivialization (pr ⁻¹' {x}) pr, x ∈ e.baseSet) :
    ∃ Φ : unitInterval × (fun z ↦ (pr z).2) ⁻¹' {0} ≃ₜ Z,
      ∀ t z, pr (Φ (t, z)) = ((pr z.1).1, t) := by
  have hpr : Continuous pr := continuous_iff_continuousAt.2 fun z ↦ by
    obtain ⟨e, he⟩ := hloc (pr z)
    exact e.continuousAt_proj (e.mem_source.2 he)
  exact bundle_unitInterval_glue_aux pr hpr (bundle_unitInterval_tube_aux pr hloc)

end HodgeLean.Foundations.Library.Families
