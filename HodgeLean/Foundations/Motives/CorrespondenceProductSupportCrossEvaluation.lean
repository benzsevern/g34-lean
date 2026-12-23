module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportPairNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomologyNaturality

@[expose] public section

/-! # Exact evaluation through original product supports and relative crosses -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluating the original supported cross after an actual normal pair
map equals evaluating its literal supported pullback on the original source cross.
Source: Hatcher, Algebraic Topology, §3.2, naturality of cup and cross products. -/
theorem productSupport_cross_evaluation_naturality
    (X V Y : TopCat.{0}) (D : Set V) (U : Set Y)
    (f : TopPair.ofSubset (X := V) Dᶜ ⟶ TopPair.ofSubset (X := Y) Uᶜ)
    (S : Set (X × V)) (T : Set (X × Y))
    (hS : ∀ a ∈ S, a.2 ∈ D) (hT : ∀ a ∈ T, a.2 ∈ U)
    (hF : ∀ a : X × V, (a.1, f.hom.right a.2) ∈ T → a ∈ S)
    (d q : ℕ) (hd : Even d) (hpos : 0 < d)
    (c : (rationalChains X).X d) (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : RelativeHomology ℚ (TopPair.ofSubset (X := V) Dᶜ) (q + 1))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (X × Y)) Tᶜ) (d + (q + 1))) :
    let F : C(X × V, X × Y) :=
      ⟨fun a => (a.1, f.hom.right a.2), continuous_fst.prodMk (f.hom.right.hom.continuous.comp continuous_snd)⟩
    relativeCohomologyEquivDualHomology ℚ _ (d + (q + 1)) β
      (relativeHomologyMap ℚ (d + (q + 1)) (productSupportEnlargement X Y T U hT)
        (rightRelativeCrossHomologyPositive X (TopPair.ofSubset (X := Y) Uᶜ) d q hd hpos c hc
          (relativeHomologyMap ℚ (q + 1) f v))) =
      relativeCohomologyEquivDualHomology ℚ _ (d + (q + 1))
        (relativeCohomologyMap ℚ (d + (q + 1))
          (a3b4_supportPairMap (TopCat.ofHom F) S T hF) β)
        (relativeHomologyMap ℚ (d + (q + 1)) (productSupportEnlargement X V S D hS)
          (rightRelativeCrossHomologyPositive X (TopPair.ofSubset (X := V) Dᶜ) d q hd hpos c hc v)) := by
  dsimp only
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  rw [← rightRelativeCrossHomologyPositive_naturality X f d q hd hpos c hc v]
  have hp := productSupportEnlargement_pair_naturality X V Y D U f S T hS hT hF
  have hm := congrArg (fun g => relativeHomologyMap ℚ (d + (q + 1)) g
    (rightRelativeCrossHomologyPositive X (TopPair.ofSubset (X := V) Dᶜ) d q hd hpos c hc v)) hp
  simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hm
  apply congrArg (relativeCohomologyEquivDualHomology ℚ _ (d + (q + 1)) β)
  with_unfolding_all exact hm.symm

end HodgeLean.Foundations.Motives
