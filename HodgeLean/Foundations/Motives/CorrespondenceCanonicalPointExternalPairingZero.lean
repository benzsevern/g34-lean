module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPointCochainEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCupEvaluationZero

@[expose] public section

/-! # Canonical top-chain pairing with terminal supported external cups
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The normalized point coclass removes the canonical top-chain factor in
an actual supported external-cup pairing, in terminal relative degree.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem canonicalTopCycleChain_point_externalCup_cross_zero_evaluation
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n) (hn : 0 < n)
    (x : ComplexPoint X) (Y : TopCat.{0}) (T : Closeds Y)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) 0)
    (v : RelativeHomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) 0) :
    let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
    relativeCohomologyEquivDualHomology ℚ _ (2 * n + 0)
      (relativeExternalCup (TopCat.of (ComplexPoint X)) Y S T (2 * n) 0
        (analyticPointLocalCoclass X n x) β)
      (relativeHomologyMap ℚ (2 * n + 0)
        (relativeExternalSupportPair (TopCat.of (ComplexPoint X)) Y S T)
        (rightRelativeCrossHomologyDegreeZero (TopCat.of (ComplexPoint X))
          (TopPair.ofSubset (T : Set Y)ᶜ) (2 * n) ⟨n, by omega⟩ (by omega)
          (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX) v)) =
      relativeCohomologyEquivDualHomology ℚ _ 0 β v := by
  let A := TopCat.of (ComplexPoint X)
  let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
  let P := TopPair.ofSubset (T : Set Y)ᶜ
  let K := (relativeChainFunctor ℚ).obj P
  obtain ⟨α, hα⟩ := relativeCupDualClass_surjective
    ((relativeChainFunctor ℚ).obj (pointComplementPair x)) (2 * n) (analyticPointLocalCoclass X n x)
  obtain ⟨ψ₀, hψ₀⟩ := relativeCupDualClass_surjective K 0 β
  let ψ : LinearMap.ker (K.sc 0).f.hom.dualMap := ψ₀
  have hψ : relativeCupDualClass K 0 ψ = β := hψ₀
  obtain ⟨v', hv⟩ := (K.sc 0).moduleCatHomologyClass_surjective v
  have hnorm := canonicalTopCycleChain_point_cocycle_evaluation X n hX x α hα
  have hα' : relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set A)ᶜ))
      (2 * n) α = analyticPointLocalCoclass X n x := hα
  have hnorm' : relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set A)ᶜ) (2 * n) α.1
      (canonicalTopCycleChain X n hX) = 1 := hnorm
  have hψnorm : ψ.1 v'.1 = relativeCohomologyEquivDualHomology ℚ P 0 β v := by
    have hh := relativeCupDualClass_evaluation K 0 ψ v'
    change relativeCohomologyEquivDualHomology ℚ P 0
      (relativeCupDualClass K 0 ψ) ((K.sc 0).moduleCatHomologyClass v') = ψ.1 v'.1 at hh
    simpa only [hψ, hv] using hh.symm
  have he := relativeExternalCup_cross_zero_evaluation A Y S T (2 * n)
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX) α ψ v'
  simpa only [A, S, P, K, hα', hψ, hv, hnorm', one_mul, hψnorm] using he

example := @canonicalTopCycleChain_point_externalCup_cross_zero_evaluation

end HodgeLean.Foundations.Motives
