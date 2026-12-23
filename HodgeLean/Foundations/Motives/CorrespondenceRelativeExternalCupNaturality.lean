module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalNormalClass

@[expose] public section

/-! # Original supported external cups under products of continuous maps -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual product map with the inverse image of the original product support. -/
def relativeExternalProductPairMap
    (X X' Y Y' : TopCat.{0}) (f : C(X', X)) (g : C(Y', Y)) (S : Closeds X) (T : Closeds Y) :
    TopPair.ofSubset (X := TopCat.of (X' × Y'))
      (((S.preimage f.continuous).preimage (continuous_fst : Continuous (Prod.fst : X' × Y' → X')) ⊓
        (T.preimage g.continuous).preimage (continuous_snd : Continuous (Prod.snd : X' × Y' → Y')) :
          Closeds (X' × Y')) : Set (X' × Y'))ᶜ ⟶
    TopPair.ofSubset (X := TopCat.of (X × Y))
      ((S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) ⊓
        T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)) : Closeds (X × Y)) : Set (X × Y))ᶜ :=
  ccm17_preimagePair (TopCat.of (X' × Y')) (TopCat.of (X × Y)) (f.prodMap g)
    (S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X)) ⊓
      T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)))

/-- Literal supported external cups pull back by the product of the original
factor pullbacks, retaining the original inverse-image support pairs. -/
theorem relativeExternalCup_product_pullback
    (X X' Y Y' : TopCat.{0}) (f : C(X', X)) (g : C(Y', Y)) (S : Closeds X) (T : Closeds Y)
    (p q : ℕ) (α : RelativeCohomology ℚ (TopPair.ofSubset (S : Set X)ᶜ) p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    relativeCohomologyMap ℚ (p + q) (relativeExternalProductPairMap X X' Y Y' f g S T)
      (relativeExternalCup X Y S T p q α β) =
    relativeExternalCup X' Y' (S.preimage f.continuous) (T.preimage g.continuous) p q
      (relativeCohomologyMap ℚ p (ccm17_preimagePair X' X f S) α)
      (relativeCohomologyMap ℚ q (ccm17_preimagePair Y' Y g T) β) := by
  let Z := TopCat.of (X × Y)
  let Z' := TopCat.of (X' × Y')
  let a : C(Z', Z) := f.prodMap g
  let A : Closeds Z := S.preimage (continuous_fst : Continuous (Prod.fst : X × Y → X))
  let B : Closeds Z := T.preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y))
  let A' : Closeds Z' := (S.preimage f.continuous).preimage
    (continuous_fst : Continuous (Prod.fst : X' × Y' → X'))
  let B' : Closeds Z' := (T.preimage g.continuous).preimage
    (continuous_snd : Continuous (Prod.snd : X' × Y' → Y'))
  have hfirst : ccm17_preimagePair Z' Z a A ≫ productSupportFirstPair X Y S =
      productSupportFirstPair X' Y' (S.preimage f.continuous) ≫ ccm17_preimagePair X' X f S := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext z
      rfl
    · ext z
      rfl
  have hsecond : ccm17_preimagePair Z' Z a B ≫ productSupportSecondPair X Y T =
      productSupportSecondPair X' Y' (T.preimage g.continuous) ≫ ccm17_preimagePair Y' Y g T := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext z
      rfl
    · ext z
      rfl
  have h₁ : relativeCohomologyMap ℚ p (ccm17_preimagePair Z' Z a A)
      (relativeCohomologyMap ℚ p (productSupportFirstPair X Y S) α) =
      relativeCohomologyMap ℚ p (productSupportFirstPair X' Y' (S.preimage f.continuous))
        (relativeCohomologyMap ℚ p (ccm17_preimagePair X' X f S) α) := by
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hfirst,
      relativeCohomologyMap_comp, LinearMap.comp_apply]
    rfl
  have h₂ : relativeCohomologyMap ℚ q (ccm17_preimagePair Z' Z a B)
      (relativeCohomologyMap ℚ q (productSupportSecondPair X Y T) β) =
      relativeCohomologyMap ℚ q (productSupportSecondPair X' Y' (T.preimage g.continuous))
        (relativeCohomologyMap ℚ q (ccm17_preimagePair Y' Y g T) β) := by
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hsecond,
      relativeCohomologyMap_comp, LinearMap.comp_apply]
    rfl
  have h := ccm17_relativeCup_pullback Z' Z a A B p q
    (relativeCohomologyMap ℚ p (productSupportFirstPair X Y S) α)
    (relativeCohomologyMap ℚ q (productSupportSecondPair X Y T) β)
  exact h.trans (congrArg₂
    (fun (u : RelativeCohomology ℚ (TopPair.ofSubset (A' : Set Z')ᶜ) p)
      (v : RelativeCohomology ℚ (TopPair.ofSubset (B' : Set Z')ᶜ) q) =>
        ccm15_relativeCup Z' A' B' p q u v) h₁ h₂)

end HodgeLean.Foundations.Motives
