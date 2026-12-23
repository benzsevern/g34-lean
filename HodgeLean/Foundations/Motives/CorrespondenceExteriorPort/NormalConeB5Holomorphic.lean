module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Charts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic Filter Topology

theorem a3b5_holFun_comp_analytic_map
    {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : an_ReducedSpace M) {U : Set M} (hU : IsOpen U) (f : M → ℂ)
    (hf : S.IsHolFun (fun y : U ↦ f y)) (g : E → M) (z : E)
    (hg : ContinuousAt g z) (hz : g z ∈ U) (i : S.atlas.ι)
    (hi : g z ∈ (S.atlas.chart i).dom)
    (ha : AnalyticAt ℂ ((S.atlas.chart i).toFun ∘ g) z) :
    AnalyticAt ℂ (f ∘ g) z := by
  obtain ⟨V, hV, hzV, F, hF, hEq⟩ := hf ⟨g z, hz⟩ i hi
  have hcomp := hF.comp (f := (S.atlas.chart i).toFun ∘ g) ha
  apply hcomp.congr
  filter_upwards [hg.eventually (hV.mem_nhds hzV), hg.eventually (hU.mem_nhds hz),
    hg.eventually ((S.atlas.chart i).isOpen_dom.mem_nhds hi)] with y hyV hyU hyi
  exact (hEq ⟨g y, hyU⟩ ⟨hyV, hyi⟩).symm

theorem a3b5_holChart_comp_analytic_map
    (X : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart X.hom e)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → ComplexPoint X) (z : E) (hg : ContinuousAt g z)
    (hz : g z ∈ e.source) (i : (f4_analytification X).atlas.ι)
    (hi : g z ∈ ((f4_analytification X).atlas.chart i).dom)
    (ha : AnalyticAt ℂ (((f4_analytification X).atlas.chart i).toFun ∘ g) z) :
    AnalyticAt ℂ (e ∘ g) z := by
  exact (AnalyticAt.pi fun j ↦ a3b5_holFun_comp_analytic_map _ e.open_source
    (fun y ↦ (e y).1 j) (he.1 j) g z hg hz i hi ha).prod
    (AnalyticAt.pi fun j ↦ a3b5_holFun_comp_analytic_map _ e.open_source
      (fun y ↦ (e y).2 j) (he.2 j) g z hg hz i hi ha)

theorem a3b5_holChart_transition_of_inverse
    (X : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] {r r' c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph (ComplexPoint X) ((Fin r' → ℂ) × (Fin c → ℂ)))
    (he' : a3b4_IsHolChart X.hom e')
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (i : (f4_analytification X).atlas.ι)
    (hi : x ∈ ((f4_analytification X).atlas.chart i).dom)
    (ha : AnalyticAt ℂ (((f4_analytification X).atlas.chart i).toFun ∘ e.symm) (e x)) :
    AnalyticAt ℂ (e.symm.trans e') (e x) := by
  exact a3b5_holChart_comp_analytic_map X e' he' e.symm (e x)
    (e.symm.continuousAt (e.map_source hx)) (by rwa [e.left_inv hx]) i
    (by rwa [e.left_inv hx]) ha

#print axioms a3b5_holChart_transition_of_inverse
#print axioms a3b5_holChart_comp_analytic_map
#print axioms a3b5_holFun_comp_analytic_map
end HodgeLean.Adapters
