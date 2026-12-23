module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5AnalyticGraph
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5InverseGraph
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5HolomorphicModel

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open Filter Topology Set
open HodgeLean.Foundations.Analytic

theorem a3b5_holSplit_inverse_analytic
    {M : Type} [TopologicalSpace M] (S : an_ReducedSpace M) {r c : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (he₁ : ∀ j, S.IsHolFun (fun y : e.source ↦ (e y).1 j))
    (he₂ : ∀ j, S.IsHolFun (fun y : e.source ↦ (e y).2 j))
    (x : M) (hx : x ∈ e.source) (i : S.atlas.ι) (hi : x ∈ (S.atlas.chart i).dom) :
    AnalyticAt ℂ ((S.atlas.chart i).toFun ∘ e.symm) (e x) := by
  obtain ⟨N₁, hN₁, hxN₁, hN₁s, H₁, hH₁, heq₁⟩ :=
    a3b5_holMap_local_representation S e.open_source (fun y ↦ (e y).1) he₁ x hx i hi
  obtain ⟨N₂, hN₂, hxN₂, hN₂s, H₂, hH₂, heq₂⟩ :=
    a3b5_holMap_local_representation S e.open_source (fun y ↦ (e y).2) he₂ x hx i hi
  let C := S.atlas.chart i
  let f := C.toFun ∘ e.symm
  have hgraph : anf_IsAnalyticNear {p | p.2 = f p.1} (e x, f (e x)) := by
    have h := a3b5_inverse_graph_of_model C e x hx hi (N₁ ∩ N₂) (hN₁.inter hN₂)
      ⟨hxN₁, hxN₂⟩ (fun y hy ↦ hN₁s hy.1) (fun w ↦ (H₁ w, H₂ w)) (hH₁.prod hH₂)
      (fun y hy ↦ Prod.ext (heq₁ y ⟨hy.1.1, hy.2⟩) (heq₂ y ⟨hy.1.2, hy.2⟩))
    simpa only [f, Function.comp_apply, e.left_inv hx] using h
  have hf : ∀ᶠ z in 𝓝 (e x), ContinuousAt f z := by
    have hv : e x ∈ e.target ∩ e.symm ⁻¹' C.dom := by
      refine ⟨e.map_source hx, ?_⟩
      change e.symm (e x) ∈ C.dom
      rwa [e.left_inv hx]
    filter_upwards [(e.symm.isOpen_inter_preimage C.isOpen_dom).mem_nhds hv] with z hz
    exact ((anf_chart_continuousOn C).continuousAt (C.isOpen_dom.mem_nhds hz.2)).comp
      (e.symm.continuousAt hz.1)
  apply AnalyticAt.pi
  intro j
  exact a3b5_analyticAt_of_graph_general (fun z ↦ f z j) (e x)
    (hf.mono fun z hz ↦ (continuous_apply j).continuousAt.comp hz)
    (a3b5_scalar_graph_of_vector_graph f (e x) hf.self_of_nhds hgraph j)

#print axioms a3b5_holSplit_inverse_analytic
end HodgeLean.Adapters
