module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPointCochainEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCupEvaluation

@[expose] public section

/-! # Canonical top-chain pairing with actual point-supported external cups -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The normalized point coclass removes the canonical top-chain factor in
an actual supported external-cup pairing, in every positive relative degree. -/
theorem canonicalTopCycleChain_point_externalCup_cross_evaluation
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n) (hn : 0 < n)
    (x : ComplexPoint X) (Y : TopCat.{0}) (T : Closeds Y) (q : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) (q + 1))
    (v : RelativeHomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) (q + 1)) :
    let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
    relativeCohomologyEquivDualHomology ℚ _ (2 * n + (q + 1))
      (relativeExternalCup (TopCat.of (ComplexPoint X)) Y S T (2 * n) (q + 1)
        (analyticPointLocalCoclass X n x) β)
      (relativeHomologyMap ℚ (2 * n + (q + 1))
        (relativeExternalSupportPair (TopCat.of (ComplexPoint X)) Y S T)
        (rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X))
          (TopPair.ofSubset (T : Set Y)ᶜ) (2 * n) q ⟨n, by omega⟩ (by omega)
          (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX) v)) =
      relativeCohomologyEquivDualHomology ℚ _ (q + 1) β v := by
  let A := TopCat.of (ComplexPoint X)
  let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
  let P := TopPair.ofSubset (T : Set Y)ᶜ
  let K := (relativeChainFunctor ℚ).obj P
  obtain ⟨α, hα⟩ := relativeCupDualClass_surjective
    ((relativeChainFunctor ℚ).obj (pointComplementPair x)) (2 * n) (analyticPointLocalCoclass X n x)
  obtain ⟨ψ₀, hψ₀⟩ := relativeCupDualClass_surjective K (q + 1) β
  let ψ : LinearMap.ker (K.sc (q + 1)).f.hom.dualMap := ψ₀
  have hψ : relativeCupDualClass K (q + 1) ψ = β := hψ₀
  obtain ⟨v', hv⟩ := (K.sc (q + 1)).moduleCatHomologyClass_surjective v
  have hnorm := canonicalTopCycleChain_point_cocycle_evaluation X n hX x α hα
  have hα' : relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set A)ᶜ))
      (2 * n) α = analyticPointLocalCoclass X n x := hα
  have hnorm' : relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set A)ᶜ) (2 * n) α.1
      (canonicalTopCycleChain X n hX) = 1 := hnorm
  have hψnorm : ψ.1 v'.1 = relativeCohomologyEquivDualHomology ℚ P (q + 1) β v := by
    have hh := relativeCupDualClass_evaluation K (q + 1) ψ v'
    change relativeCohomologyEquivDualHomology ℚ P (q + 1)
      (relativeCupDualClass K (q + 1) ψ) ((K.sc (q + 1)).moduleCatHomologyClass v') = ψ.1 v'.1 at hh
    simpa only [hψ, hv] using hh.symm
  have he := relativeExternalCup_cross_evaluation A Y S T (2 * n) q
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX) α ψ v'
  simpa only [A, S, P, K, hα', hψ, hv, hnorm', one_mul, hψnorm] using he

end HodgeLean.Foundations.Motives
