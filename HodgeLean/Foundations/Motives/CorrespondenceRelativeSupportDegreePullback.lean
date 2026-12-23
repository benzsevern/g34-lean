module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSupportTransport

@[expose] public section

/-! # Original pair pullbacks and simultaneous support and degree transport -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pullback after transport is pullback through the literal support
comparison, followed by the same degree equality. -/
theorem relativeCohomologyMap_support_degree_transport
    (Y : TopCat.{0}) (A B : Closeds Y) (h : A = B)
    (P : TopPair) (f : P ⟶ TopPair.ofSubset (B : Set Y)ᶜ)
    (m n : ℕ) (hmn : m = n)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    relativeCohomologyMap ℚ n f (hc9kc_transport (Y := Y) h hmn α) =
      hmn ▸ relativeCohomologyMap ℚ m (f ≫ equalSupportPairMap Y A B h) α := by
  subst B
  subst n
  change relativeCohomologyMap ℚ m f α =
    relativeCohomologyMap ℚ m (f ≫ 𝟙 (TopPair.ofSubset (A : Set Y)ᶜ)) α
  rw [Category.comp_id]

end HodgeLean.Foundations.Motives
