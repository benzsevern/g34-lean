module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalCoclassChartRestriction

@[expose] public section

/-! # Actual normal-coclass normalization on a flattened restricted chart
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A normalization on an open neighbourhood persists on the actual
flattened neighbourhood of the restricted original chart.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
theorem normal_coclass_flattened_refinement {M : Type} [TopologicalSpace M]
    (r p : ℕ) (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : M) (hx : x ∈ e.source)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of M) Sᶜ) (2 * p))
    (U : Set M) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    (hβ : relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap U S) β =
      chartNormalProjectionCoclass (Fin r → ℂ) p e S hS U hUe) :
    let e' := e.restrOpen U hU
    let hx' : x ∈ e'.source := ⟨hx, hxU⟩
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e' x hx'
    relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap W S) β =
      chartNormalProjectionCoclass (Fin r → ℂ) p e' S (fun y hy => hS y hy.1) W
        (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e' x hx') := by
  dsimp only
  let e' := e.restrOpen U hU
  have hx' : x ∈ e'.source := ⟨hx, hxU⟩
  let W := flattenedSupportNeighborhood (Fin r → ℂ) p e' x hx'
  let hW := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e' x hx'
  have hWU : (W : Set M) ⊆ U := fun y hy => (hW hy).2
  have hβ1 : relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap U S) β =
      (1 : ℚ) • chartNormalProjectionCoclass (Fin r → ℂ) p e S hS U hUe := by
    rw [one_smul]
    exact hβ
  have h := a3b4a_classLocal_normalization_mono e S hS hWU hUe β 1 hβ1
  rw [one_smul] at h
  exact h.trans (chartNormalProjectionCoclass_restrOpen (Fin r → ℂ) p e S hS U hU W hW).symm

end HodgeLean.Foundations.Motives
