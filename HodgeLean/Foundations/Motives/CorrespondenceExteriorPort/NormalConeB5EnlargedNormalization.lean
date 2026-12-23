module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Comparison

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

theorem a3b5_normalized_enlarge (M : TopCat.{0}) (S T : Set M) (hST : S ⊆ T)
    (r c : ℕ) (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ e.source, y ∈ T ↔ (e y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source)
    (β : RelativeCohomology ℚ (TopPair.ofSubset Sᶜ) (2 * c))
    (hβ : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap W S) β =
      chartNormalProjectionCoclass (Fin r → ℂ) c e S hS W hW) :
    relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap W T)
      (a3b5_enlarge hST (2 * c) β) =
      chartNormalProjectionCoclass (Fin r → ℂ) c e T hT W hW := by
  have hh := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportEnlargePairMap W hST)) hβ
  rw [a3b5_chartCoclass_enlarge c e S T hST hS hT W hW,
    ← LinearMap.comp_apply, ← relativeCohomologyMap_comp] at hh
  unfold a3b5_enlarge
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  exact hh

#print axioms a3b5_normalized_enlarge
end HodgeLean.Adapters
