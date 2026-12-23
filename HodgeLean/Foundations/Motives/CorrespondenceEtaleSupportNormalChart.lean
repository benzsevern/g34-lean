module

public import HodgeLean.Adapters.NormalConeB4aGysinEmbeddedSupportNormalOpen
public import HodgeLean.Adapters.NormalConeB4aClassAnalyticInverseFinite

@[expose] public section

/-! # Normal charts from actual locally invertible tangential support coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters Filter Topology
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual embedded analytic support parametrization whose tangential
coordinates form a local homeomorphism supplies an original normal chart
with identity vertical derivative.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4; Fulton, Intersection Theory, §7.1. -/
theorem support_normal_chart_of_tangential_local_homeomorphism
    {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (γ : AlgebraicCycle Z ℚ) {r c : ℕ}
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin r → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : OpenPartialHomeomorph E (Fin r → ℂ))
    (h : E → ((Fin r → ℂ) × (Fin c → ℂ)))
    (hh : AnalyticOnNhd ℂ h e.source)
    (he : Topology.IsEmbedding (fun z : e.source => h z.1))
    (hfirst : ∀ z ∈ e.source, (h z).1 = e z)
    (hS : ∀ y ∈ Φ.source, y ∈ a3b4_cycleSupport q γ ↔ Φ y ∈ h '' e.source)
    (x : E) (hx : x ∈ e.source) (hΦx : h x ∈ Φ.target) :
    ∃ C : A3b4aGysinNormalChart q γ c, C.point = Φ.symm (h x) ∧
      HasFDerivAt (fun v => (C.chart (Φ.symm ((h x).1, v + (h x).2))).2)
        (ContinuousLinearMap.id ℂ (Fin c → ℂ)) 0 := by
  have hea : AnalyticOnNhd ℂ e e.source := by
    intro z hz
    have ha := ((ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin c → ℂ)).analyticAt (h z)).comp (hh z hz)
    apply ha.congr
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact hfirst w hw
  have hei := a3b4a_classAnalyticInverse_finiteDimensional e hea
  let h' := h ∘ e.symm
  have he' : Topology.IsEmbedding (fun t : e.target => h' t.1) := by
    change Topology.IsEmbedding ((fun z : e.source => h z.1) ∘ e.toHomeomorphSourceTarget.symm)
    exact he.comp e.toHomeomorphSourceTarget.symm.isEmbedding
  have himage : h' '' e.target = h '' e.source := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨e.symm t, e.map_target ht, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, e.map_source hz, by change h (e.symm (e z)) = h z; rw [e.left_inv hz]⟩
  have hh' : AnalyticAt ℂ h' (e x) := by
    have ha : AnalyticAt ℂ h (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact hh x hx
    exact ha.comp (hei (e x) (e.map_source hx))
  have hfirst' : (fun t => (h' t).1) =ᶠ[nhds (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with t ht
    change (h (e.symm t)).1 = t
    rw [hfirst _ (e.map_target ht), e.right_inv ht]
  have hd : HasFDerivAt (fun t => (h' t).1) (ContinuousLinearMap.id ℂ (Fin r → ℂ)) (e x) :=
    (hasFDerivAt_id (𝕜 := ℂ) (e x)).congr_of_eventuallyEq hfirst'
  have hp : IsUnit (fderiv ℂ (fun t => (h' t).1) (e x)) := by
    rw [hd.fderiv]
    exact isUnit_one
  have hx' : h' (e x) ∈ Φ.target := by
    change h (e.symm (e x)) ∈ Φ.target
    rw [e.left_inv hx]
    exact hΦx
  have hS' : ∀ y ∈ Φ.source, y ∈ a3b4_cycleSupport q γ ↔ Φ y ∈ h' '' e.target := by
    intro y hy
    rw [himage]
    exact hS y hy
  obtain ⟨C, hC, hderiv⟩ := a3b4a_gysin_open_embedded_support_normal_chart γ Φ hΦ h'
    e.target e.open_target he' (e x) (e.map_source hx) hh' hp hx' hS'
  refine ⟨C, ?_, ?_⟩
  · simpa only [h', Function.comp_apply, e.left_inv hx] using hC
  · simpa only [h', Function.comp_apply, e.left_inv hx] using hderiv

end HodgeLean.Foundations.Motives
