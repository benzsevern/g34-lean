module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportPairNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossDegreeZero

@[expose] public section

/-! # Original support naturality for terminal relative crosses
-/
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
theorem productSupport_cross_zero_evaluation_naturality
    (X V Y : TopCat.{0}) (D : Set V) (U : Set Y)
    (f : TopPair.ofSubset (X := V) Dᶜ ⟶ TopPair.ofSubset (X := Y) Uᶜ)
    (S : Set (X × V)) (T : Set (X × Y))
    (hS : ∀ a ∈ S, a.2 ∈ D) (hT : ∀ a ∈ T, a.2 ∈ U)
    (hF : ∀ a : X × V, (a.1, f.hom.right a.2) ∈ T → a ∈ S)
    (d : ℕ) (hd : Even d) (hpos : 0 < d)
    (c : (rationalChains X).X d) (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : RelativeHomology ℚ (TopPair.ofSubset (X := V) Dᶜ) 0)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (X × Y)) Tᶜ) (d + 0)) :
    let F : C(X × V, X × Y) :=
      ⟨fun a => (a.1, f.hom.right a.2), continuous_fst.prodMk (f.hom.right.hom.continuous.comp continuous_snd)⟩
    relativeCohomologyEquivDualHomology ℚ _ (d + 0) β
      (relativeHomologyMap ℚ (d + 0) (productSupportEnlargement X Y T U hT)
        (rightRelativeCrossHomologyDegreeZero X (TopPair.ofSubset (X := Y) Uᶜ) d hd hpos c hc
          (relativeHomologyMap ℚ 0 f v))) =
      relativeCohomologyEquivDualHomology ℚ _ (d + 0)
        (relativeCohomologyMap ℚ (d + 0)
          (a3b4_supportPairMap (TopCat.ofHom F) S T hF) β)
        (relativeHomologyMap ℚ (d + 0) (productSupportEnlargement X V S D hS)
          (rightRelativeCrossHomologyDegreeZero X (TopPair.ofSubset (X := V) Dᶜ) d hd hpos c hc v)) := by
  dsimp only
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  rw [← rightRelativeCrossHomologyDegreeZero_naturality X f d hd hpos c hc v]
  have hp := productSupportEnlargement_pair_naturality X V Y D U f S T hS hT hF
  have hm := congrArg (fun g => relativeHomologyMap ℚ (d + 0) g
    (rightRelativeCrossHomologyDegreeZero X (TopPair.ofSubset (X := V) Dᶜ) d hd hpos c hc v)) hp
  simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hm
  apply congrArg (relativeCohomologyEquivDualHomology ℚ _ (d + 0) β)
  with_unfolding_all exact hm.symm

example := @productSupport_cross_zero_evaluation_naturality

end HodgeLean.Foundations.Motives
