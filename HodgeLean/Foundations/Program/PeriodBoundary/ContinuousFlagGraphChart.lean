module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry
public import HodgeLean.Foundations.Program.PeriodBoundary.ContinuousFlagGraphCoordinates
public import HodgeLean.Foundations.Program.PeriodBoundary.FlagGraphHolomorphicProjection
public import HodgeLean.Foundations.Program.PeriodBoundary.FlagGraphInteriorFrames
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryChartFrameTransport

@[expose] public section


/-! # Local graph coordinates of continuous flags with holomorphic interior -/
noncomputable section
open Topology Manifold
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

/-- A constant-rank continuous flag has continuous graph coordinates
near each point. Holomorphic frames on an open interior give holomorphic
matrix entries there, by the inverse minor formula. No boundary estimate
or variation of Hodge structure is part of this linear algebra statement.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
Grassmannian coordinate charts and holomorphic vector bundles. -/
theorem continuous_flag_graph_chart_aux
    {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
    (Ω I : TopologicalSpace.Opens (Fin n → ℂ)) (hI : I ≤ Ω)
    (Ψ : (Fin n → ℂ) → d1b_Flag H) (hΨ : ContinuousOn Ψ Ω)
    (Φ : I → d1b_Flag H) (heq : ∀ u : I, Ψ u = Φ u)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn (Fin n → ℂ) (fun u ↦ Φ u p) Set.univ)
    (p : ℤ) (r : ℕ) (hr : ∀ u ∈ Ω, Module.finrank ℂ (Ψ u p) = r)
    (a : Fin n → ℂ) (ha : a ∈ Ω) :
    ∃ U : TopologicalSpace.Opens (Fin n → ℂ), a ∈ U ∧ U ≤ Ω ∧
      ∃ (s : ℕ) (e : (Fin r ⊕ Fin s → ℂ) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H))
        (f : (Fin n → ℂ) → Matrix (Fin s) (Fin r) ℂ),
        (∀ k i, ContinuousOn (fun u ↦ f u k i) U) ∧
        (∀ k i, AnalyticOnNhd ℂ (fun u ↦ f u k i) (U ∩ I)) ∧
        (∀ u ∈ U, (Submodule.span ℂ (Set.range (boundary_graphFrame (f u)))).map
          e.toLinearMap = Ψ u p) := by
  classical
  obtain ⟨U, haU, hU, s, e, f, hc, hg, K, hproj⟩ :=
    flag_graph_continuous_coordinates Ω Ψ hΨ p r hr a ha
  refine ⟨U, haU, hU, s, e, f, hc, ?_, hg⟩
  intro k i
  apply HodgeLean.Foundations.AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn_fin
    (U.isOpen.inter I.isOpen)
  intro u hu
  obtain ⟨O, hO, huO, hOI, m, σ, hσ, hspan⟩ :=
    flag_graph_interior_frames I (fun v ↦ Φ v p) (hΦ p) ⟨u, hu.2⟩
  have hs : ∀ v ∈ O, LinearIndependent ℂ (fun j ↦ σ j v) ∧
      Submodule.span ℂ (Set.range fun j ↦ σ j v) = Ψ v p := by
    intro v hv
    refine ⟨(hspan v hv).1, (hspan v hv).2.trans ?_⟩
    exact (congrFun (heq ⟨v, hOI hv⟩) p).symm
  obtain ⟨hKu, _⟩ := hproj u hu.1
  obtain ⟨T, hd, ht, _⟩ := flag_graph_oblique_frame Ψ hO huO σ hσ hs hKu
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)))
  let q := (e.trans (d1b_euclid H)).toContinuousLinearEquiv
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (Sum.inr k)).comp
      (q.symm.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ E
        (q (Pi.single (Sum.inl i) 1))))
  have hev : (fun v ↦ f v k i) =ᶠ[𝓝 u] (fun v ↦ L (T v)) := by
    filter_upwards [U.isOpen.mem_nhds hu.1, ht] with v hv htv
    obtain ⟨hKv, he⟩ := hproj v hv
    rw [he k i]
    change _ = e.symm ((d1b_euclid H).symm (T v
      (d1b_euclid H (e (Pi.single (Sum.inl i) 1))))) (Sum.inr k)
    rw [← htv hKv]
    rfl
  exact ((L.differentiableAt.comp u hd.self_of_nhds).congr_of_eventuallyEq
    hev).differentiableWithinAt

#print axioms continuous_flag_graph_chart_aux
end HodgeLean.Foundations.Program
