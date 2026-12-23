module

public import HodgeLean.Foundations.Motives.CorrespondenceChartModelPointSupport

@[expose] public section

/-! # Exact normalized point coclasses after original chart-model support transport -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pullback to the actual inverse-image point support, followed by its
literal support equality transport, is the original normalized model coclass. -/
theorem normalizedChartCoclass_chartModel_preimage_pullback
    {M : Type} [TopologicalSpace M] [T1Space M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    let S : Closeds M := ⟨{x}, isClosed_singleton⟩
    let f := chartModelContinuousMap d e x hx
    hc9kc_transport (Y := TopCat.of (Fin d → ℂ)) (chartModelPointSupport_preimage d e x hx) rfl
      (relativeCohomologyMap ℚ (2 * d)
        (ccm17_preimagePair (TopCat.of (Fin d → ℂ)) (TopCat.of M) f S)
        (normalizedRelativeCoclass (localClassOfChart d e x hx) (localClassOfChart_ne_zero d e x hx))) =
      normalizedPointCoclass d := by
  let Z := TopCat.of (Fin d → ℂ)
  let S : Closeds M := ⟨{x}, isClosed_singleton⟩
  let f := chartModelContinuousMap d e x hx
  let A := S.preimage f.continuous
  let B := ccm17_zeroSupport Z d (ContinuousMap.id (Fin d → ℂ))
  let h := chartModelPointSupport_preimage d e x hx
  let b := normalizedRelativeCoclass (localClassOfChart d e x hx) (localClassOfChart_ne_zero d e x hx)
  let β := relativeCohomologyMap ℚ (2 * d) (ccm17_preimagePair Z (TopCat.of M) f S) b
  have hp : equalSupportPairMap Z A B h ≫ ccm17_preimagePair Z (TopCat.of M) f S =
      chartModelEmbeddingPair d e x hx := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext z
      rfl
    · ext z
      rfl
  have ht := supportTransport_relativeCohomologyMap Z A B h (2 * d) β
  have hc := LinearMap.congr_fun
    (relativeCohomologyMap_comp ℚ (2 * d) (equalSupportPairMap Z A B h)
      (ccm17_preimagePair Z (TopCat.of M) f S)) b
  exact ht.trans (hc.symm.trans ((congrArg (fun a => relativeCohomologyMap ℚ (2 * d) a b) hp).trans
    (normalizedChartCoclass_chartModelEmbedding_pullback d e x hx)))

end HodgeLean.Foundations.Motives
