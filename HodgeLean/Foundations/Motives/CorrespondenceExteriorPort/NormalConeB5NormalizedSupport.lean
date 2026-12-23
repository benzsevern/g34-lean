module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Comparison
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartOffSupport

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

theorem a3b5_normalized_point_mem_support (M : TopCat.{0}) (S T : Set M)
    (hTS : T ⊆ S) (hT : IsClosed T) (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : M) (hx : x ∈ e.source) (hxS : x ∈ S)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := M) Tᶜ) (2 * c))
    (W : Set M) (hW : W ⊆ e.source) (hWo : IsOpen W) (hxW : x ∈ W)
    (hβ : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap W S)
      (a3b5_enlarge hTS (2 * c) β) =
        chartNormalProjectionCoclass (Fin r → ℂ) c e S hS W hW) : x ∈ T := by
  by_contra hxT
  let e' := e.restrOpen (W ∩ Tᶜ) (hWo.inter hT.isOpen_compl)
  have hx' : x ∈ e'.source := ⟨hx, hxW, hxT⟩
  have hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0 := fun y hy => hS y hy.1
  have hx0 : (e' x).2 = 0 := (hS x hx).mp hxS
  let N := flattenedSupportNeighborhood (Fin r → ℂ) c e' x hx'
  have hN : (N : Set M) ⊆ e'.source :=
    flattenedSupportNeighborhood_subset_source _ c e' x hx'
  have hNW : (N : Set M) ⊆ W := fun _ hy => (hN hy).2.1
  have haway : ∀ y ∈ (N : Set M), y ∉ T := fun _ hy => (hN hy).2.2
  letI := neighborhoodSupportRelativeCohomology_subsingleton M T (2 * c) N haway
  have hz : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap N T) β = 0 :=
    Subsingleton.elim _ _
  have hz' : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap N S)
      (a3b5_enlarge hTS (2 * c) β) = 0 := by
    have heq : a3b4_neighborhoodPairMap N S ≫
        a3b4_supportPairMap (𝟙 M) S T (fun _ h => hTS h) =
        neighborhoodSupportEnlargePairMap N hTS ≫ a3b4_neighborhoodPairMap N T := rfl
    rw [a3b5_enlarge, ← LinearMap.comp_apply, ← relativeCohomologyMap_comp, heq,
      relativeCohomologyMap_comp, LinearMap.comp_apply, hz, map_zero]
  have heq := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap hNW S)) hβ
  rw [chartNormalProjectionCoclass_restrict, ← LinearMap.comp_apply,
    ← relativeCohomologyMap_comp] at heq
  change relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap N S)
    (a3b5_enlarge hTS (2 * c) β) = _ at heq
  rw [hz'] at heq
  have hzero : chartNormalProjectionCoclass (Fin r → ℂ) c e' S hS' N hN = 0 := heq.symm
  have hn := chartNormalProjectionCoclass_apply_normalClass (Fin r → ℂ) c e' S hS' x hx' hx0
  rw [hzero, map_zero, LinearMap.zero_apply] at hn
  exact zero_ne_one hn

#print axioms a3b5_normalized_point_mem_support
end HodgeLean.Adapters
