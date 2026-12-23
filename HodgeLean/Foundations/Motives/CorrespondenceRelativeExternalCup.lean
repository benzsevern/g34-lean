module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCupCochainIdentification
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductSubset
public import HodgeLean.Foundations.Library.Singular.ProductFaces

@[expose] public section

/-! # Literal supported external cups for two spaces -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The first projection with its actual inverse-image support. -/
def productSupportFirstPair (X Y : TopCat.{0}) (S : Closeds X) :
    TopPair.ofSubset (X := TopCat.of (X × Y)) (S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) : Set (X × Y))ᶜ ⟶
      TopPair.ofSubset (S : Set X)ᶜ :=
  TopPair.ofSubsetHom (productFirst X Y) (fun _ h => h)

/-- The second projection with its actual inverse-image support. -/
def productSupportSecondPair (X Y : TopCat.{0}) (T : Closeds Y) :
    TopPair.ofSubset (X := TopCat.of (X × Y)) (T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)) : Set (X × Y))ᶜ ⟶
      TopPair.ofSubset (T : Set Y)ᶜ :=
  TopPair.ofSubsetHom (productSecond X Y) (fun _ h => h)

/-- The supported external cup is the original supported cup of the two
original relative projection pullbacks. -/
def relativeExternalCup (X Y : TopCat.{0}) (S : Closeds X) (T : Closeds Y) (p q : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (S : Set X)ᶜ) p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (X × Y))
        ((S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) ⊓ T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)) : Closeds (X × Y)) : Set (X × Y))ᶜ)
      (p + q) :=
  ccm15_relativeCup (TopCat.of (X × Y)) (S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X))) (T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y))) p q
    (relativeCohomologyMap ℚ p (productSupportFirstPair X Y S) α)
    (relativeCohomologyMap ℚ q (productSupportSecondPair X Y T) β)

/-- The original right-product subset comparison followed by the literal
identity support intersection comparison. -/
def relativeExternalSupportPair (X Y : TopCat.{0}) (S : Closeds X) (T : Closeds Y) :
    rightProductPair X (TopPair.ofSubset (T : Set Y)ᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of (X × Y))
        ((S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) ⊓ T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)) : Closeds (X × Y)) : Set (X × Y))ᶜ :=
  (rightProductPairSubsetIso X Y (T : Set Y)ᶜ).hom ≫
    supportIntersectionPairMap (TopCat.of (X × Y))
      (S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) : Set (X × Y)) (T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)) : Set (X × Y))

end HodgeLean.Foundations.Motives
