module

public import HodgeLean.Foundations.Motives.CorrespondenceChartParametrizationEmbedding
public import HodgeLean.Foundations.Motives.CorrespondenceEtaleSupportNormalChart
public import HodgeLean.Foundations.Motives.CorrespondenceOpenSupportParametrization
public import HodgeLean.Adapters.NormalConeB4aGysinSmoothParametrization
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PrescribedChart

@[expose] public section

/-! # Actual normal charts from smooth open support parametrizations -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-- An original smooth open parametrization of the actual support, with
locally invertible tangential projection, gives an original normal chart
transverse with coefficient one to the original coordinate slice.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4; Fulton, Intersection Theory, §7.1. -/
theorem smooth_support_projection_normal_chart
    (X Z : Over (Spec ↧ℂ)) (d r c : ℕ)
    [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (γ : AlgebraicCycle Z.left ℚ)
    (Φ : OpenPartialHomeomorph (ComplexPoint Z) ((Fin r → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart Z.hom Φ) (i : X ⟶ Z)
    (hiS : ∀ z, Point.map i z ∈ a3b4_cycleSupport Z.hom γ)
    (hi : IsOpenEmbedding (fun z => (⟨Point.map i z, hiS z⟩ : a3b4_cycleSupport Z.hom γ)))
    (e : OpenPartialHomeomorph (ComplexPoint X) (Fin r → ℂ))
    (he : e.source ⊆ Point.map i ⁻¹' Φ.source)
    (hfirst : ∀ z ∈ e.source, (Φ (Point.map i z)).1 = e z)
    (x : ComplexPoint X) (hx : x ∈ e.source) :
    ∃ C : A3b4aGysinNormalChart Z.hom γ c, C.point = Point.map i x ∧
      HasFDerivAt (fun v => (C.chart (Φ.symm ((Φ (Point.map i x)).1,
        v + (Φ (Point.map i x)).2))).2) (ContinuousLinearMap.id ℂ (Fin c → ℂ)) 0 := by
  let S : Set (ComplexPoint Z) := a3b4_cycleSupport Z.hom γ
  have hi' : IsOpenEmbedding (fun z : ComplexPoint X => (⟨Point.map i z, hiS z⟩ : S)) := hi
  let χ := chartAt (Fin d → ℂ) x
  have hxχ : x ∈ χ.source := mem_chart_source _ x
  let t := χ.symm.trans e
  have hxt : χ x ∈ t.source := by
    refine ⟨χ.map_source hxχ, ?_⟩
    change χ.symm (χ x) ∈ e.source
    rw [χ.left_inv hxχ]
    exact hx
  let U := χ.source ∩ e.source
  have hU : IsOpen U := χ.open_source.inter e.open_source
  have hxU : x ∈ U := ⟨hxχ, hx⟩
  obtain ⟨W, hW, hxW, hWS⟩ := exists_ambient_open_support_parametrization
    S (Point.map i) hiS hi' U hU x hxU
  let Ψ := Φ.restrOpen W hW
  have hhol : a3b4_IsHolChart Z.hom Ψ := a3b4g_isHolChart_restrOpen Φ hΦ W hW
  have hxΨ : Point.map i x ∈ Ψ.source := ⟨he hx, hxW⟩
  have hparamU (a : Fin d → ℂ) (ha : a ∈ t.source) : χ.symm a ∈ U :=
    ⟨χ.map_target ha.1, ha.2⟩
  have hparamΨ (a : Fin d → ℂ) (ha : a ∈ t.source) : Point.map i (χ.symm a) ∈ Ψ.source := by
    refine ⟨he ha.2, ?_⟩
    have hw : Point.map i (χ.symm a) ∈ W ∩ S := by
      rw [hWS]
      exact ⟨χ.symm a, hparamU a ha, rfl⟩
    exact hw.1
  let h := fun a : Fin d → ℂ => Ψ (Point.map i (χ.symm a))
  have hh : AnalyticOnNhd ℂ h t.source := by
    have hreg := a3b4a_gysin_smooth_source_coordinate_parametrization X Z d r c i Φ hΦ x
    intro a ha
    exact hreg a ⟨ha.1, he ha.2⟩
  have hval : IsEmbedding (Subtype.val : S → ComplexPoint Z) :=
    IsEmbedding.subtypeVal
  have hiAmbient : IsEmbedding (Point.map i) := hval.comp hi'.isEmbedding
  have hemb : IsEmbedding (fun a : t.source => h a.1) := by
    exact chart_parametrization_isEmbedding χ Φ (Point.map i) hiAmbient t.source
      (fun a ha => ha.1) (fun a ha => (hparamΨ a ha).1)
  have hfirst' : ∀ a ∈ t.source, (h a).1 = t a := by
    intro a ha
    exact hfirst _ ha.2
  have hsupport : ∀ z ∈ Ψ.source, z ∈ a3b4_cycleSupport Z.hom γ ↔ Ψ z ∈ h '' t.source := by
    intro z hz
    constructor
    · intro hs
      have hzu : z ∈ Point.map i '' U := by rw [← hWS]; exact ⟨hz.2, hs⟩
      obtain ⟨u, hu, huz⟩ := hzu
      have hχu : χ u ∈ t.source := by
        refine ⟨χ.map_source hu.1, ?_⟩
        change χ.symm (χ u) ∈ e.source
        rw [χ.left_inv hu.1]
        exact hu.2
      refine ⟨χ u, hχu, ?_⟩
      change Ψ (Point.map i (χ.symm (χ u))) = Ψ z
      rw [χ.left_inv hu.1, huz]
    · rintro ⟨a, ha, haz⟩
      have hzi : Point.map i (χ.symm a) = z := Ψ.injOn (hparamΨ a ha) hz haz
      exact hzi ▸ hiS (χ.symm a)
  have hpx : h (χ x) = Ψ (Point.map i x) := by
    change Ψ (Point.map i (χ.symm (χ x))) = Ψ (Point.map i x)
    rw [χ.left_inv hxχ]
  have hpxt : h (χ x) ∈ Ψ.target := hpx.symm ▸ Ψ.map_source hxΨ
  obtain ⟨C, hC, hderiv⟩ := support_normal_chart_of_tangential_local_homeomorphism (Z := Z.left) (q := Z.hom) γ Ψ hhol
    t h hh hemb hfirst' hsupport (χ x) hxt hpxt
  refine ⟨C, ?_, ?_⟩
  · exact hC.trans (by rw [hpx, Ψ.left_inv hxΨ])
  · simpa only [hpx, Ψ, OpenPartialHomeomorph.coe_restrOpen,
      OpenPartialHomeomorph.coe_restrOpen_symm] using hderiv

end HodgeLean.Foundations.Motives
