module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedProductCoclassPullback
public import HodgeLean.Foundations.Motives.CorrespondenceRelativePairingPullbackTransport

@[expose] public section

/-! # Exact external point-cup evaluation on compressed chart classes -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The literal external chart coclass evaluates to one on the exact
compressed product chart class, with its original degree equality. -/
theorem compressedProductChart_external_coclass_evaluation
    {M : Type} [TopologicalSpace M] [T1Space M]
    (n r : ℕ) (e : OpenPartialHomeomorph M (Fin n → ℂ)) (x : M) (hx : x ∈ e.source) :
    let V := TopCat.of (Fin r → ℂ)
    let S : Closeds M := ⟨{x}, isClosed_singleton⟩
    let T : Closeds V := ⟨{0}, isClosed_singleton⟩
    relativeCohomologyEquivDualHomology ℚ (pointComplementPair (x, (0 : Fin r → ℂ))) (2 * n + 2 * r)
      (relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointSupportPair (TopCat.of M) V x 0)
        (relativeExternalCup (TopCat.of M) V S T (2 * n) (2 * r)
          (normalizedRelativeCoclass (localClassOfChart n e x hx) (localClassOfChart_ne_zero n e x hx))
          (normalizedPointCoclass r)))
      ((show 2 * (n + r) = 2 * n + 2 * r by ring) ▸
        localClassOfChart (n + r) (compressedProductChart n r e x hx) (x, 0)
          (mem_compressedProductChart_source n r e x hx)) = 1 := by
  let V := TopCat.of (Fin r → ℂ)
  let S : Closeds M := ⟨{x}, isClosed_singleton⟩
  let T : Closeds V := ⟨{0}, isClosed_singleton⟩
  let P := puncturedPair ℂ (n + r)
  let Q := pointComplementPair (x, (0 : Fin r → ℂ))
  let d := 2 * n + 2 * r
  let hd : 2 * (n + r) = d := by dsimp [d]; ring
  let α := normalizedRelativeCoclass (localClassOfChart n e x hx) (localClassOfChart_ne_zero n e x hx)
  let Γ := relativeCohomologyMap ℚ d (externalPointSupportPair (TopCat.of M) V x 0)
    (relativeExternalCup (TopCat.of M) V S T (2 * n) (2 * r) α (normalizedPointCoclass r))
  let f := fullChartInversePointPair (n + r) (compressedProductChart n r e x hx) (x, 0)
    (compressedProductChart_target n r e x hx) (compressedProductChart_zero n r e x hx)
  have hn := fullChartInversePointPair_standard (n + r) (compressedProductChart n r e x hx) (x, 0)
    (mem_compressedProductChart_source n r e x hx)
    (compressedProductChart_target n r e x hx) (compressedProductChart_zero n r e x hx)
  have he := relativePairing_pullback_degree_transport P Q f (2 * (n + r)) d hd Γ
    (standardComplexLocalClass ℚ (n + r))
  have hn' := congrArg (fun v : RelativeHomology ℚ Q (2 * (n + r)) =>
    relativeCohomologyEquivDualHomology ℚ Q d Γ (hd ▸ v)) hn
  have hp := compressedProductChart_external_coclass_pullback n r e x hx
  have hp' := congrArg (fun a : RelativeCohomology ℚ P d =>
    relativeCohomologyEquivDualHomology ℚ P d a (hd ▸ standardComplexLocalClass ℚ (n + r))) hp
  exact hn'.symm.trans (he.trans (hp'.trans
    ((relativePairing_degree_transport P (2 * (n + r)) d hd (normalizedPointCoclass (n + r))
      (standardComplexLocalClass ℚ (n + r))).trans (normalizedPointCoclass_standard_evaluation (n + r)))))

end HodgeLean.Foundations.Motives
