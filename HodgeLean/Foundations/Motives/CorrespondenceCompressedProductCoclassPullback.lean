module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedProductPairComparison
public import HodgeLean.Foundations.Motives.CorrespondenceExternalPointModelNormalization

@[expose] public section

/-! # Actual normalized external cups under inverse compressed product charts -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual external product of a normalized chart coclass and the
normal point coclass has exact standard normalization in the inverse
compressed product chart. -/
theorem compressedProductChart_external_coclass_pullback
    {M : Type} [TopologicalSpace M] [T1Space M]
    (n r : ℕ) (e : OpenPartialHomeomorph M (Fin n → ℂ)) (x : M) (hx : x ∈ e.source) :
    let V := TopCat.of (Fin r → ℂ)
    let S : Closeds M := ⟨{x}, isClosed_singleton⟩
    let T : Closeds V := ⟨{0}, isClosed_singleton⟩
    relativeCohomologyMap ℚ (2 * n + 2 * r)
      (fullChartInversePointPair (n + r) (compressedProductChart n r e x hx) (x, 0)
        (compressedProductChart_target n r e x hx) (compressedProductChart_zero n r e x hx))
      (relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointSupportPair (TopCat.of M) V x 0)
        (relativeExternalCup (TopCat.of M) V S T (2 * n) (2 * r)
          (normalizedRelativeCoclass (localClassOfChart n e x hx) (localClassOfChart_ne_zero n e x hx))
          (normalizedPointCoclass r))) =
      (show 2 * (n + r) = 2 * n + 2 * r by ring) ▸ normalizedPointCoclass (n + r) := by
  let U := TopCat.of (Fin n → ℂ)
  let V := TopCat.of (Fin r → ℂ)
  let Z := TopCat.of (U × V)
  let S : Closeds M := ⟨{x}, isClosed_singleton⟩
  let T : Closeds V := ⟨{0}, isClosed_singleton⟩
  let f := chartModelContinuousMap n e x hx
  let A := S.preimage f.continuous
  let B := ccm17_zeroSupport U n (ContinuousMap.id (Fin n → ℂ))
  let A' : Closeds Z := A.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
    T.preimage (continuous_snd : Continuous (Prod.snd : U × V → V))
  let B' : Closeds Z := B.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
    T.preimage (continuous_snd : Continuous (Prod.snd : U × V → V))
  let hp : A' = B' := congrArg (fun (C : Closeds U) =>
    C.preimage (continuous_fst : Continuous (Prod.fst : U × V → U)) ⊓
      T.preimage (continuous_snd : Continuous (Prod.snd : U × V → V)))
    (chartModelPointSupport_preimage n e x hx)
  let α := normalizedRelativeCoclass (localClassOfChart n e x hx) (localClassOfChart_ne_zero n e x hx)
  let γ := relativeExternalCup (TopCat.of M) V S T (2 * n) (2 * r) α (normalizedPointCoclass r)
  let p := relativeExternalProductPairMap (TopCat.of M) U V V f (ContinuousMap.id V) S T
  have ht := normalizedChartExternalCup_first_model_pullback n e x hx V T (2 * r)
    (normalizedPointCoclass r)
  have htransport := supportTransport_relativeCohomologyMap Z A' B' hp (2 * n + 2 * r)
    (relativeCohomologyMap ℚ (2 * n + 2 * r) p γ)
  have ht' : relativeCohomologyMap ℚ (2 * n + 2 * r) (equalSupportPairMap Z A' B' hp)
      (relativeCohomologyMap ℚ (2 * n + 2 * r) p γ) =
      relativeExternalCup U V B T (2 * n) (2 * r) (normalizedPointCoclass n) (normalizedPointCoclass r) :=
    htransport.symm.trans ht
  have hmap := congrArg
    (fun a => relativeCohomologyMap ℚ (2 * n + 2 * r) a γ)
    (compressedProductChart_inverse_support_pair n r e x hx)
  have hmap' : relativeCohomologyMap ℚ (2 * n + 2 * r)
      (fullChartInversePointPair (n + r) (compressedProductChart n r e x hx) (x, 0)
        (compressedProductChart_target n r e x hx) (compressedProductChart_zero n r e x hx))
      (relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointSupportPair (TopCat.of M) V x 0) γ) =
      relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointModelPair n r)
        (relativeCohomologyMap ℚ (2 * n + 2 * r) (equalSupportPairMap Z A' B' hp)
          (relativeCohomologyMap ℚ (2 * n + 2 * r) p γ)) := by
    simp only [relativeCohomologyMap_comp, LinearMap.comp_apply] at hmap
    with_unfolding_all exact hmap
  exact hmap'.trans ((congrArg (fun a => relativeCohomologyMap ℚ (2 * n + 2 * r)
    (externalPointModelPair n r) a) ht').trans (externalPointModelPair_cup_pullback n r))

end HodgeLean.Foundations.Motives
