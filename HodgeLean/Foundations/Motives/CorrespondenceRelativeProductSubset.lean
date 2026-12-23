module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductChains

@[expose] public section

/-! # The original relative product pair in its actual subset presentation
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original embedded product pair is isomorphic to the literal inverse-image
subset pair, with the identity on the actual ambient product.
Source: Hatcher, Algebraic Topology, §2.1, topological pairs. -/
def rightProductPairSubsetIso (X Y : TopCat.{0}) (A : Set Y) :
    rightProductPair X (TopPair.ofSubset A) ≅
      TopPair.ofSubset (X := TopCat.of (X × Y)) (Prod.snd ⁻¹' A) where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom
    ⟨fun a => ⟨(a.1, a.2.1), a.2.2⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩) rfl
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom
    ⟨fun a => (a.1.1, ⟨a.1.2, a.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩) rfl
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a
      rfl
    · rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a
      rfl
    · rfl

end HodgeLean.Foundations.Motives
