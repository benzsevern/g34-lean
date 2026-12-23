module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-! # Actual embeddings through original source and ambient coordinate charts -/
namespace HodgeLean.Foundations.Motives

/-- An original embedding read between the original inverse source chart
and ambient chart remains an embedding on every specified parameter subset.
Source: Munkres, Topology, §§16, 18. -/
theorem chart_parametrization_isEmbedding
    {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [TopologicalSpace F]
    (χ : OpenPartialHomeomorph M E) (Φ : OpenPartialHomeomorph N F)
    (i : M → N) (hi : Topology.IsEmbedding i) (U : Set E)
    (hU : U ⊆ χ.target) (hΦ : ∀ a ∈ U, i (χ.symm a) ∈ Φ.source) :
    Topology.IsEmbedding (fun a : U => Φ (i (χ.symm a.1))) := by
  have hχ : Topology.IsEmbedding (fun a : χ.target => χ.symm a.1) := χ.symm.isEmbedding_restrict
  have hinc : Topology.IsEmbedding (Set.inclusion hU) := Topology.IsEmbedding.inclusion hU
  have hraw : Topology.IsEmbedding (fun a : U => i (χ.symm a.1)) := hi.comp (hχ.comp hinc)
  have hc : Topology.IsEmbedding (fun a : U => (⟨i (χ.symm a.1), hΦ a.1 a.2⟩ : Φ.source)) :=
    hraw.codRestrict Φ.source (fun a => hΦ a.1 a.2)
  exact Φ.isEmbedding_restrict.comp hc

end HodgeLean.Foundations.Motives
