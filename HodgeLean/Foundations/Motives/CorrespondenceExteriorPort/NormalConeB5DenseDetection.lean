module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DetectionAt

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicTopology.Singular TopologicalSpace

theorem a3b5_restrict_eq_of_dense_germs
    {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c n : ℕ) (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S A : Set M)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hAS : A ⊆ S) (hSA : S ⊆ closure A)
    (a : M) (ha : a ∈ e.source) (ha0 : (e a).2 = 0) (V : Set M)
    (hV : (flattenedSupportNeighborhood E c e a ha : Set M) ⊆ V)
    (α β : RelativeCohomology ℚ (neighborhoodSupportComplementPair V S) n)
    (hloc : ∀ b ∈ A ∩ V, ∃ (W : Set M) (hWV : W ⊆ V), IsOpen W ∧ b ∈ W ∧
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hWV S) α =
        relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hWV S) β) :
    relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hV S) α =
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hV S) β := by
  let N := flattenedSupportNeighborhood E c e a ha
  have haA : a ∈ closure A := hSA ((hS a ha).mpr ha0)
  obtain ⟨b, hbN, hbA⟩ := mem_closure_iff_nhds.mp haA N
    (N.isOpen.mem_nhds (mem_flattenedSupportNeighborhood E c e a ha))
  obtain ⟨W, hWV, hWo, hbW, heq⟩ := hloc b ⟨hbA, hV hbN⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply a3b5_flattened_detection_at c n e S hS a ha ha0 b hbN (hAS hbA) W hWo hbW
  intro U hUN hUW
  have hcomp : neighborhoodSupportInclusionPairMap hUN S ≫
      neighborhoodSupportInclusionPairMap hV S =
      neighborhoodSupportInclusionPairMap hUW S ≫
        neighborhoodSupportInclusionPairMap hWV S := rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp,
    relativeCohomologyMap_comp, LinearMap.comp_apply, map_sub, heq, sub_self, map_zero]

#print axioms a3b5_restrict_eq_of_dense_germs
end HodgeLean.Adapters
