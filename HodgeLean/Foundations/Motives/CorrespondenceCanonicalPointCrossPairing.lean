module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPointExternalPairing
public import HodgeLean.Foundations.Motives.CorrespondenceExternalPointSupportPair
public import HodgeLean.Foundations.Motives.CorrespondenceRelativePairingDegreeTransport

@[expose] public section

/-! # Exact canonical cross pairing in the original product point complement -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual canonical top cross pairs to one with the original external
point coclass through any literal product point-pair comparison. -/
theorem canonicalTopCycleChain_externalCup_point_pair_evaluation
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n) (hn : 0 < n)
    (r k : ℕ) (hs : 2 * r = k + 1) (x : ComplexPoint X)
    (R : rightProductPair (TopCat.of (ComplexPoint X)) (puncturedPair ℂ r) ⟶
      pointComplementPair (x, (0 : Fin r → ℂ)))
    (hR : R ≫ externalPointSupportPair (TopCat.of (ComplexPoint X)) (TopCat.of (Fin r → ℂ)) x 0 =
      relativeExternalSupportPair (TopCat.of (ComplexPoint X)) (TopCat.of (Fin r → ℂ))
        (⟨{x}, isClosed_singleton⟩ : Closeds (ComplexPoint X))
        (⟨{0}, isClosed_singleton⟩ : Closeds (Fin r → ℂ))) :
    let V := TopCat.of (Fin r → ℂ)
    let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
    let T : Closeds V := ⟨{0}, isClosed_singleton⟩
    relativeCohomologyEquivDualHomology ℚ (pointComplementPair (x, (0 : Fin r → ℂ))) (2 * n + (k + 1))
      (relativeCohomologyMap ℚ (2 * n + (k + 1))
        (externalPointSupportPair (TopCat.of (ComplexPoint X)) V x 0)
        (relativeExternalCup (TopCat.of (ComplexPoint X)) V S T (2 * n) (k + 1)
          (analyticPointLocalCoclass X n x) (hs ▸ normalizedPointCoclass r)))
      (relativeHomologyMap ℚ (2 * n + (k + 1)) R
        (rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X)) (puncturedPair ℂ r)
          (2 * n) k ⟨n, by omega⟩ (by omega)
          (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
          (hs ▸ standardComplexLocalClass ℚ r))) = 1 := by
  let A := TopCat.of (ComplexPoint X)
  let V := TopCat.of (Fin r → ℂ)
  let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
  let T : Closeds V := ⟨{0}, isClosed_singleton⟩
  let P := pointComplementPair (x, (0 : Fin r → ℂ))
  let Q := TopPair.ofSubset (X := TopCat.of (A × V))
    ((S.preimage (continuous_fst : Continuous (Prod.fst : A × V → A)) ⊓
      T.preimage (continuous_snd : Continuous (Prod.snd : A × V → V))) : Set (A × V))ᶜ
  let β : RelativeCohomology ℚ (puncturedPair ℂ r) (k + 1) := hs ▸ normalizedPointCoclass r
  let w : RelativeHomology ℚ (puncturedPair ℂ r) (k + 1) := hs ▸ standardComplexLocalClass ℚ r
  let γ := relativeExternalCup A V S T (2 * n) (k + 1) (analyticPointLocalCoclass X n x) β
  let v := rightRelativeCrossHomologyPositive A (puncturedPair ℂ r) (2 * n) k ⟨n, by omega⟩
    (by omega) (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX) w
  have he := canonicalTopCycleChain_point_externalCup_cross_evaluation X n hX hn x V T k β w
  have hβ := (relativePairing_degree_transport (puncturedPair ℂ r) (2 * r) (k + 1) hs
    (normalizedPointCoclass r) (standardComplexLocalClass ℚ r)).trans
      (normalizedPointCoclass_standard_evaluation r)
  have hm : relativeHomologyMap ℚ (2 * n + (k + 1))
      (externalPointSupportPair A V x 0) (relativeHomologyMap ℚ (2 * n + (k + 1)) R v) =
      relativeHomologyMap ℚ (2 * n + (k + 1)) (relativeExternalSupportPair A V S T) v := by
    have hh := congrArg (fun a => relativeHomologyMap ℚ (2 * n + (k + 1)) a v) hR
    simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hh
    with_unfolding_all exact hh
  have he' : relativeCohomologyEquivDualHomology ℚ Q (2 * n + (k + 1)) γ
      (relativeHomologyMap ℚ (2 * n + (k + 1)) (relativeExternalSupportPair A V S T) v) = 1 :=
    he.trans hβ
  change relativeCohomologyEquivDualHomology ℚ P (2 * n + (k + 1))
    (relativeCohomologyMap ℚ (2 * n + (k + 1)) (externalPointSupportPair A V x 0) γ)
    (relativeHomologyMap ℚ (2 * n + (k + 1)) R v) = 1
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  exact (congrArg (relativeCohomologyEquivDualHomology ℚ Q (2 * n + (k + 1)) γ) hm).trans he'

end HodgeLean.Foundations.Motives
