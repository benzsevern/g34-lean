module

public import HodgeLean.Foundations.Motives.CorrespondenceExternalPointModelPair
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSupportDegreePullback

@[expose] public section

/-! # Normalization of the literal external point cup under inverse concatenation -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original supported external point cup pulls back through inverse
concatenation to the fixed point coclass with its exact degree transport. -/
theorem externalPointModelPair_cup_pullback (n r : ℕ) :
    let U := TopCat.of (Fin n → ℂ)
    let V := TopCat.of (Fin r → ℂ)
    let A := ccm17_zeroSupport U n (ContinuousMap.id (Fin n → ℂ))
    let B := ccm17_zeroSupport V r (ContinuousMap.id (Fin r → ℂ))
    relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointModelPair n r)
      (relativeExternalCup U V A B (2 * n) (2 * r)
        (normalizedPointCoclass n) (normalizedPointCoclass r)) =
      (show 2 * (n + r) = 2 * n + 2 * r by ring) ▸ normalizedPointCoclass (n + r) := by
  let U := TopCat.of (Fin n → ℂ)
  let V := TopCat.of (Fin r → ℂ)
  let Z := TopCat.of (U × V)
  let A := ccm17_zeroSupport U n (ContinuousMap.id (Fin n → ℂ))
  let B := ccm17_zeroSupport V r (ContinuousMap.id (Fin r → ℂ))
  let F : C(Z, Fin n → ℂ) := ContinuousMap.fst
  let G : C(Z, Fin r → ℂ) := ContinuousMap.snd
  let H := hc9k_appendCoordinates F G
  let S := ccm17_zeroSupport Z (n + r) H
  let T : Closeds Z := A.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
    B.preimage (continuous_snd : Continuous (Prod.snd : U × V → V))
  let hST : S = T := hc9kc_zeroSupport_append F G
  let hd : 2 * (n + r) = 2 * n + 2 * r := by ring
  have hc := relativeExternalCup_normalClass U V n r
    (ContinuousMap.id (Fin n → ℂ)) (ContinuousMap.id (Fin r → ℂ))
  have hc' : relativeExternalCup U V A B (2 * n) (2 * r)
      (normalizedPointCoclass n) (normalizedPointCoclass r) =
      hc9kc_transport (Y := Z) hST hd (ccm17_normalClass Z (n + r) H) := by
    have hc₀ : relativeExternalCup U V A B (2 * n) (2 * r)
        (ccm17_normalClass U n (ContinuousMap.id (Fin n → ℂ)))
        (ccm17_normalClass V r (ContinuousMap.id (Fin r → ℂ))) =
        hc9kc_transport (Y := Z) hST hd (ccm17_normalClass Z (n + r) H) := hc
    have hc₁ := congrArg₂
      (fun (a : RelativeCohomology ℚ (TopPair.ofSubset (A : Set U)ᶜ) (2 * n))
        (b : RelativeCohomology ℚ (TopPair.ofSubset (B : Set V)ᶜ) (2 * r)) =>
          relativeExternalCup U V A B (2 * n) (2 * r) a b)
      (relativeNormalClass_identity n) (relativeNormalClass_identity r)
    exact hc₁.symm.trans hc₀
  have hi : (externalPointModelPair n r ≫ equalSupportPairMap Z S T hST) ≫
      ccm17_normalPair Z (n + r) H = 𝟙 (puncturedPair ℂ (n + r)) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v
      apply Subtype.ext
      exact (a3b5_appendCoordinatesEquiv n r).apply_symm_apply v.1
    · ext v
      exact (a3b5_appendCoordinatesEquiv n r).apply_symm_apply v
  have hn : relativeCohomologyMap ℚ (2 * (n + r))
      (externalPointModelPair n r ≫ equalSupportPairMap Z S T hST)
      (ccm17_normalClass Z (n + r) H) = normalizedPointCoclass (n + r) := by
    unfold ccm17_normalClass
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hi,
      relativeCohomologyMap_id, LinearMap.id_apply]
  have hmap := congrArg
    (fun a : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Z)ᶜ) (2 * n + 2 * r) =>
      relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointModelPair n r) a) hc'
  exact hmap.trans ((relativeCohomologyMap_support_degree_transport Z S T hST
    (puncturedPair ℂ (n + r)) (externalPointModelPair n r) (2 * (n + r)) (2 * n + 2 * r)
    hd (ccm17_normalClass Z (n + r) H)).trans
      (congrArg (fun a : RelativeCohomology ℚ (puncturedPair ℂ (n + r)) (2 * (n + r)) => hd ▸ a) hn))

end HodgeLean.Foundations.Motives
