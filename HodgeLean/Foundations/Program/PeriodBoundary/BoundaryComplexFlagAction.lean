module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section


/-! # Complex polarization isometries on the compact dual -/
noncomputable section
open Module Set Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

/-- A complex polarization isometry preserves the compact dual, including
the retained Hodge-step dimensions.
Source: Carlson--Müller-Stach--Peters, Period Mappings and Period Domains,
§4.3; Schmid, Invent. Math. 22 (1973), §3. -/
theorem boundary_complex_isometry_mem_compactDual
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    (e : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (he : ∀ x y, Q.baseChange ℂ (e x) (e y) = Q.baseChange ℂ x y)
    {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f) :
    d1b_act e G ∈ d1b_CompactDual n Q f := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p q hpq
    exact Submodule.map_mono (hG.1.antitone hpq)
  · obtain ⟨a, ha⟩ := hG.1.exhaustive
    refine ⟨a, ?_⟩
    change (G a).map e.toLinearMap = ⊤
    rw [ha, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨c, hc⟩ := hG.1.separated
    exact ⟨c, by change (G c).map e.toLinearMap = ⊥; rw [hc, Submodule.map_bot]⟩
  · intro p
    change (G (n - p + 1)).map e.toLinearMap =
      (Q.baseChange ℂ).orthogonal ((G p).map e.toLinearMap)
    rw [hG.1.orthogonal p]
    exact PeriodDomainGeometryGeo_map_orthogonal _ e he (G p)
  · intro p
    exact (e.finrank_map_eq (G p)).trans (hG.2 p)

#print axioms boundary_complex_isometry_mem_compactDual
end HodgeLean.Foundations.Program
