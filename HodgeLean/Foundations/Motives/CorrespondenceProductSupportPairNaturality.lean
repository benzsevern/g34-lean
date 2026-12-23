module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportEnlargement
public import HodgeLean.Adapters.NormalConeB4aGysinTransverseSum
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossNaturality

@[expose] public section

/-! # Original product support maps under actual maps of normal pairs -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual product of a pair map and the identity commutes with the
literal support enlargements, retaining the original ambient functions. -/
theorem productSupportEnlargement_pair_naturality
    (X V Y : TopCat.{0}) (D : Set V) (U : Set Y)
    (f : TopPair.ofSubset (X := V) Dᶜ ⟶ TopPair.ofSubset (X := Y) Uᶜ)
    (S : Set (X × V)) (T : Set (X × Y))
    (hS : ∀ a ∈ S, a.2 ∈ D) (hT : ∀ a ∈ T, a.2 ∈ U)
    (hF : ∀ a : X × V, (a.1, f.hom.right a.2) ∈ T → a ∈ S) :
    let F : C(X × V, X × Y) :=
      ⟨fun a => (a.1, f.hom.right a.2), continuous_fst.prodMk (f.hom.right.hom.continuous.comp continuous_snd)⟩
    productSupportEnlargement X V S D hS ≫
        a3b4_supportPairMap (TopCat.ofHom F) S T hF =
      rightProductPairMap X f ≫ productSupportEnlargement X Y T U hT := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext a
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (ConcreteCategory.congr_hom (TopPair.Hom.w f) a.2).symm
  · ext a
    rfl

end HodgeLean.Foundations.Motives
