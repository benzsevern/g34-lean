module

public import HodgeLean.Foundations.Program.PeriodBoundary.ContinuousFlagGraphAlgebra
public import HodgeLean.Foundations.Program.PeriodBoundary.FlagGraphProjection

@[expose] public section


noncomputable section
open Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

/-- Continuous fixed-rank subspaces have continuous local graph coordinates. -/
theorem flag_graph_continuous_coordinates
    {X H : Type*} [TopologicalSpace X]
    [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
    (Ω : TopologicalSpace.Opens X) (Ψ : X → d1b_Flag H)
    (hΨ : ContinuousOn Ψ Ω) (p : ℤ) (r : ℕ)
    (hr : ∀ u ∈ Ω, Module.finrank ℂ (Ψ u p) = r)
    (a : X) (ha : a ∈ Ω) :
    ∃ U : TopologicalSpace.Opens X, a ∈ U ∧ U ≤ Ω ∧
      ∃ (s : ℕ) (e : (Fin r ⊕ Fin s → ℂ) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H))
        (f : X → Matrix (Fin s) (Fin r) ℂ),
        (∀ k i, ContinuousOn (fun u ↦ f u k i) U) ∧
        (∀ u ∈ U, (Submodule.span ℂ (Set.range (boundary_graphFrame (f u)))).map
          e.toLinearMap = Ψ u p) ∧
        (∃ K : Submodule ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)))),
          ∀ u ∈ U, ∃ h : IsCompl ((Ψ u p).map (d1b_euclid H).toLinearMap) K,
            ∀ k i, f u k i = e.symm ((d1b_euclid H).symm
              (((Ψ u p).map (d1b_euclid H).toLinearMap).projection K h
                (d1b_euclid H (e (Pi.single (Sum.inl i) 1))))) (Sum.inr k)) := by
  classical
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)))
  let W : X → Submodule ℂ E := fun u ↦ (Ψ u p).map (d1b_euclid H).toLinearMap
  have hP : ContinuousOn (fun u ↦ (W u).starProjection) Ω :=
    (PeriodDomainGeometryGeo_continuous_proj p).comp_continuousOn hΨ
  obtain ⟨K, hK⟩ := (W a).exists_isCompl
  obtain ⟨s, e, he⟩ := flag_graph_adapted_marking (W a) K hK r
    (by rw [LinearEquiv.finrank_map_eq]; exact hr a ha)
  let O := {G : d1b_Flag H | IsUnit (PeriodDomainGeometryGeo_complOp K (d1b_proj (G p)))}
  have hO : IsOpen O := (PeriodDomainGeometryGeo_isOpen_isCompl K).preimage
    (PeriodDomainGeometryGeo_continuous_proj p)
  let U : TopologicalSpace.Opens X := ⟨↑Ω ∩ Ψ ⁻¹' O,
    hΨ.isOpen_inter_preimage Ω.isOpen hO⟩
  have hUK : ∀ u ∈ U, IsCompl (W u) K := fun u hu ↦
    (PeriodDomainGeometryGeo_isCompl_iff_isUnit (W u) K).mpr hu.2
  have haU : a ∈ U := ⟨ha, (PeriodDomainGeometryGeo_isCompl_iff_isUnit (W a) K).mp hK⟩
  obtain ⟨T, hT, hTeq⟩ := flag_graph_continuous_oblique W U
    (hP.mono Set.inter_subset_left) K hUK
  let q := e.toContinuousLinearEquiv
  let f : X → Matrix (Fin s) (Fin r) ℂ := fun u ↦ Matrix.of
    (fun k i ↦ q.symm (T u (q (Pi.single (Sum.inl i) 1))) (Sum.inr k))
  refine ⟨U, haU, fun u hu ↦ hu.1, s, e.trans (d1b_euclid H).symm, f, ?_, ?_, ?_⟩
  · intro k i
    exact (continuous_apply (Sum.inr k)).comp_continuousOn
      (q.symm.continuous.comp_continuousOn (hT.clm_apply continuousOn_const))
  · intro u hu
    have hn : ∀ x i, e.symm (T u (e x)) (Sum.inl i) = x (Sum.inl i) := by
      intro x i
      have hm : (T u (e x)) - e x ∈ K := by
        rw [hTeq u hu]
        change (W u).projection K (hUK u hu) (e x) - e x ∈ K
        have hp := Submodule.projection_apply_mem (hUK u hu).symm (e x)
        rw [Submodule.projection_eq_self_sub_projection (hUK u hu)] at hp
        exact K.neg_mem hp |> fun h ↦ by simpa only [neg_sub] using h
      have hz := (he _).mpr hm i
      rw [map_sub, Pi.sub_apply, LinearEquiv.symm_apply_apply, sub_eq_zero] at hz
      exact hz
    have hg := flag_graph_of_normalized_operator e (W u)
      (by rw [LinearEquiv.finrank_map_eq]; exact hr u hu.1)
      (T u).toLinearMap
      (fun x ↦ by rw [hTeq u hu]; exact Submodule.projection_apply_mem _ x) hn
    have hg' : (Submodule.span ℂ (Set.range (boundary_graphFrame (f u)))).map
        e.toLinearMap = W u := hg
    change _ = Ψ u p
    rw [LinearEquiv.coe_trans, Submodule.map_comp, hg']
    change ((Ψ u p).map (d1b_euclid H).toLinearMap).map
      (d1b_euclid H).symm.toLinearMap = _
    rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]
  · refine ⟨K, fun u hu ↦ ⟨hUK u hu, fun k i ↦ ?_⟩⟩
    simp only [f, Matrix.of_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, hTeq u hu]
    rfl

#print axioms flag_graph_continuous_coordinates
end HodgeLean.Foundations.Program
