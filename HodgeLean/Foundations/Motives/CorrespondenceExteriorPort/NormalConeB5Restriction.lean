module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicTopology.Singular TopologicalSpace

theorem a3b5_flattened_detection
    {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c n : ℕ) (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S : Set M)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (a : M) (ha : a ∈ e.source) (ha0 : (e a).2 = 0)
    (W : Set M) (hW : IsOpen W) (haW : a ∈ W)
    (α : RelativeCohomology ℚ (neighborhoodSupportComplementPair
      (flattenedSupportNeighborhood E c e a ha : Set M) S) n)
    (hα : ∀ (U : Set M) (hUN : U ⊆ flattenedSupportNeighborhood E c e a ha),
      U ⊆ W → relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hUN S) α = 0) :
    α = 0 := by
  by_cases hn : n = 2 * c
  · subst n
    let N := flattenedSupportNeighborhood E c e a ha
    let e' := e.restrOpen (W ∩ N) (hW.inter N.isOpen)
    have haN : a ∈ N := mem_flattenedSupportNeighborhood E c e a ha
    have ha' : a ∈ e'.source := ⟨ha, haW, haN⟩
    have hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0 := fun y hy => hS y hy.1
    let N' := flattenedSupportNeighborhood E c e' a ha'
    have hN'N : (N' : Set M) ⊆ N := fun y hy =>
      (flattenedSupportNeighborhood_subset_source E c e' a ha' hy).2.2
    have hN'W : (N' : Set M) ⊆ W := fun y hy =>
      (flattenedSupportNeighborhood_subset_source E c e' a ha' hy).2.1
    let ι := neighborhoodSupportInclusionPairMap hN'N S
    let v := flattenedSupportNormalClass E c e a ha S hS ha0
    let v' := flattenedSupportNormalClass E c e' a ha' S hS' ha0
    have hproj : ι ≫ chartNormalProjectionPair E c e S hS N
        (flattenedSupportNeighborhood_subset_source E c e a ha) =
        chartNormalProjectionPair E c e' S hS' N'
          (flattenedSupportNeighborhood_subset_source E c e' a ha') := rfl
    have hv : relativeHomologyMap ℚ (2 * c) ι v' = v := by
      apply chartNormalProjection_relativeHomologyMap_injective E c e S hS a ha ha0
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hproj,
        chartNormalProjection_normalClass E c e' S hS' a ha' ha0,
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

theorem a3b5_restrict_eq_of_near
    {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c n : ℕ) (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S : Set M)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (a : M) (ha : a ∈ e.source) (ha0 : (e a).2 = 0) (V W : Set M)
    (hV : (flattenedSupportNeighborhood E c e a ha : Set M) ⊆ V)
    (hW : IsOpen W) (haW : a ∈ W) (hWV : W ⊆ V)
    (α β : RelativeCohomology ℚ (neighborhoodSupportComplementPair V S) n)
    (hαβ : relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hWV S) α =
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hWV S) β) :
    relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hV S) α =
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hV S) β := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply a3b5_flattened_detection c n e S hS a ha ha0 W hW haW
  intro U hUN hUW
  have hcomp : neighborhoodSupportInclusionPairMap hUN S ≫
      neighborhoodSupportInclusionPairMap hV S =
      neighborhoodSupportInclusionPairMap hUW S ≫
        neighborhoodSupportInclusionPairMap hWV S := rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp,
    relativeCohomologyMap_comp, LinearMap.comp_apply, map_sub, hαβ, sub_self, map_zero]

end HodgeLean.Adapters
