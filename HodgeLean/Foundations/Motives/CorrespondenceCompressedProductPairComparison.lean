module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedProductChart
public import HodgeLean.Foundations.Motives.CorrespondenceFullChartPointPair
public import HodgeLean.Foundations.Motives.CorrespondenceExternalPointSupportPair
public import HodgeLean.Foundations.Motives.CorrespondenceExternalPointModelPair
public import HodgeLean.Foundations.Motives.CorrespondenceChartExternalFirstModelPullback

@[expose] public section

/-! # Actual inverse product charts and the original external-support parametrizations -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original full inverse compressed product chart factors through the
original point model and the literal first-factor support comparison. -/
theorem compressedProductChart_inverse_support_pair
    {M : Type} [TopologicalSpace M] [T1Space M]
    (n r : ℕ) (e : OpenPartialHomeomorph M (Fin n → ℂ)) (x : M) (hx : x ∈ e.source) :
    let U := TopCat.of (Fin n → ℂ)
    let V := TopCat.of (Fin r → ℂ)
    let Z := TopCat.of (U × V)
    let S : Closeds M := ⟨{x}, isClosed_singleton⟩
    let T : Closeds V := ⟨{0}, isClosed_singleton⟩
    let f := chartModelContinuousMap n e x hx
    let A := S.preimage f.continuous
    let B := ccm17_zeroSupport U n (ContinuousMap.id (Fin n → ℂ))
    let hp := congrArg (fun (C : Closeds U) =>
      C.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
        T.preimage (continuous_snd : Continuous (Prod.snd : U × V → V)))
      (chartModelPointSupport_preimage n e x hx)
    fullChartInversePointPair (n + r) (compressedProductChart n r e x hx) (x, 0)
        (compressedProductChart_target n r e x hx) (compressedProductChart_zero n r e x hx) ≫
        externalPointSupportPair (TopCat.of M) V x 0 =
      (externalPointModelPair n r ≫
        equalSupportPairMap Z
          (A.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
            T.preimage (continuous_snd : Continuous (Prod.snd : U × V → V)))
          (B.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
            T.preimage (continuous_snd : Continuous (Prod.snd : U × V → V))) hp) ≫
        relativeExternalProductPairMap (TopCat.of M) U V V f (ContinuousMap.id V) S T := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext v
    apply Subtype.ext
    rfl
  · ext v
    rfl

end HodgeLean.Foundations.Motives
