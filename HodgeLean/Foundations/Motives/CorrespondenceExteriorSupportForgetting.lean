module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs
public import HodgeLean.Foundations.Motives.CorrespondenceSupportNaturality

@[expose] public section

/-! # Forgetting the support enlargement of an exterior class
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Enlarging relative support by the ambient identity preserves the ordinary class. -/
theorem exterior_support_enlarge_absolute (T : TopCat.{0}) (S S' : Set T)
    (h : S' ⊆ S) (n : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := T) S'ᶜ) n) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := T) Sᶜ) n
      (a3b5_enlarge h n β) =
      relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := T) S'ᶜ) n β := by
  change relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := T) Sᶜ) n
    (relativeCohomologyMap ℚ n (a3b4_supportPairMap (𝟙 T) S S' (fun _ hz => h hz)) β) = _
  rw [relativeCohomologyToAbsolute_map]
  change cohomologyMap ℚ n (𝟙 T) _ = _
  rw [cohomologyMap_id, LinearMap.id_apply]

end HodgeLean.Foundations.Motives
