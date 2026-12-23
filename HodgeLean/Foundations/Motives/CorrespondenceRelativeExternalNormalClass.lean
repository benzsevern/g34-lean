module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCup
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeNormalClassPullback

@[expose] public section

/-! # Literal supported external cups of actual normal-coordinate classes -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Normal-coordinate classes on two arbitrary spaces have the original
concatenated normal-coordinate class as their supported external product. -/
theorem relativeExternalCup_normalClass
    (X Y : TopCat.{0}) (p q : ℕ) (f : C(X, Fin p → ℂ)) (g : C(Y, Fin q → ℂ)) :
    let F := f.comp (ContinuousMap.fst : C(X × Y, X))
    let G := g.comp (ContinuousMap.snd : C(X × Y, Y))
    relativeExternalCup X Y (ccm17_zeroSupport X p f) (ccm17_zeroSupport Y q g) (2 * p) (2 * q)
      (ccm17_normalClass X p f) (ccm17_normalClass Y q g) =
    hc9kc_transport (Y := TopCat.of (X × Y)) (m := 2 * (p + q)) (n := 2 * p + 2 * q)
      (hc9kc_zeroSupport_append F G) (by ring : 2 * (p + q) = 2 * p + 2 * q)
      (ccm17_normalClass (TopCat.of (X × Y)) (p + q) (hc9k_appendCoordinates F G)) := by
  let Z := TopCat.of (X × Y)
  let F := f.comp (ContinuousMap.fst : C(X × Y, X))
  let G := g.comp (ContinuousMap.snd : C(X × Y, Y))
  have h₁ : relativeCohomologyMap ℚ (2 * p)
      (productSupportFirstPair X Y (ccm17_zeroSupport X p f)) (ccm17_normalClass X p f) =
      ccm17_normalClass Z p F :=
    relativeNormalClass_preimage_pullback Z X p (ContinuousMap.fst : C(X × Y, X)) f
  have h₂ : relativeCohomologyMap ℚ (2 * q)
      (productSupportSecondPair X Y (ccm17_zeroSupport Y q g)) (ccm17_normalClass Y q g) =
      ccm17_normalClass Z q G :=
    relativeNormalClass_preimage_pullback Z Y q (ContinuousMap.snd : C(X × Y, Y)) g
  have h := congrArg₂
    (fun (a : RelativeCohomology ℚ (TopPair.ofSubset (ccm17_zeroSupport Z p F : Set Z)ᶜ) (2 * p))
      (b : RelativeCohomology ℚ (TopPair.ofSubset (ccm17_zeroSupport Z q G : Set Z)ᶜ) (2 * q)) =>
        ccm15_relativeCup Z (ccm17_zeroSupport Z p F) (ccm17_zeroSupport Z q G) (2 * p) (2 * q) a b) h₁ h₂
  exact h.trans (hc9kc_product_general p Z q F G)

end HodgeLean.Foundations.Motives
