module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Restriction

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicTopology.Singular TopologicalSpace

theorem a3b5_flattened_detection_at
    {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c n : ℕ) (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S : Set M)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (a : M) (ha : a ∈ e.source) (ha0 : (e a).2 = 0)
    (b : M) (hbN : b ∈ flattenedSupportNeighborhood E c e a ha)
    (hbS : b ∈ S) (W : Set M) (hW : IsOpen W) (hbW : b ∈ W)
    (α : RelativeCohomology ℚ (neighborhoodSupportComplementPair
      (flattenedSupportNeighborhood E c e a ha : Set M) S) n)
    (hα : ∀ (U : Set M) (hUN : U ⊆ flattenedSupportNeighborhood E c e a ha),
      U ⊆ W → relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hUN S) α = 0) :
    α = 0 := by
  by_cases hn : n = 2 * c
  · subst n
    let N := flattenedSupportNeighborhood E c e a ha
    let e' := e.restrOpen (W ∩ N) (hW.inter N.isOpen)
    have hb : b ∈ e.source := flattenedSupportNeighborhood_subset_source E c e a ha hbN
    have hb0 : (e b).2 = 0 := (hS b hb).mp hbS
    have hb' : b ∈ e'.source := ⟨hb, hbW, hbN⟩
    have hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0 := fun y hy => hS y hy.1
    let N' := flattenedSupportNeighborhood E c e' b hb'
    have hN'N : (N' : Set M) ⊆ N := fun y hy =>
      (flattenedSupportNeighborhood_subset_source E c e' b hb' hy).2.2
    have hN'W : (N' : Set M) ⊆ W := fun y hy =>
      (flattenedSupportNeighborhood_subset_source E c e' b hb' hy).2.1
    let ι := neighborhoodSupportInclusionPairMap hN'N S
    let v := flattenedSupportNormalClass E c e a ha S hS ha0
    let v' := flattenedSupportNormalClass E c e' b hb' S hS' hb0
    have hproj : ι ≫ chartNormalProjectionPair E c e S hS N
        (flattenedSupportNeighborhood_subset_source E c e a ha) =
        chartNormalProjectionPair E c e' S hS' N'
          (flattenedSupportNeighborhood_subset_source E c e' b hb') := rfl
    have hv : relativeHomologyMap ℚ (2 * c) ι v' = v := by
      apply chartNormalProjection_relativeHomologyMap_injective E c e S hS a ha ha0
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hproj,
        chartNormalProjection_normalClass E c e' S hS' b hb' hb0,
        chartNormalProjection_normalClass E c e S hS a ha ha0]
    have hval : relativeCohomologyEquivDualHomology ℚ
        (neighborhoodSupportComplementPair (N : Set M) S) (2 * c) α v = 0 := by
      rw [← hv, ← relativeCohomologyEquivDualHomology_relativeCohomologyMap,
        hα N' hN'N hN'W, map_zero, LinearMap.zero_apply]
    apply (relativeCohomologyEquivDualHomology ℚ
      (neighborhoodSupportComplementPair (N : Set M) S) (2 * c)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    have hz : z ∈ Submodule.span ℚ {v} := by
      rw [span_flattenedSupportNormalClass_eq_top E c e S hS a ha ha0]
      trivial
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul, hval, smul_zero, LinearMap.zero_apply]
  · have hzero := (standardComplexLocalHomology_isZero_of_ne c n hn).of_iso
      (flattenedSupportRelativeHomologyIso E c e a ha S hS ha0 n)
    apply (relativeCohomologyEquivDualHomology ℚ _ n).injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    have hz : z = 0 := (ModuleCat.isZero_iff_subsingleton.mp hzero).elim _ _
    rw [hz, map_zero, LinearMap.zero_apply]

#print axioms a3b5_flattened_detection_at
end HodgeLean.Adapters
