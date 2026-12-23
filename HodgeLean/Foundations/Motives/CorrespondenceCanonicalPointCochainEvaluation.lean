module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopChainEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalLocalOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeDualAbsoluteCycle

@[expose] public section

/-! # Actual point cocycles on the canonical top-chain representative -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual representative of the normalized point coclass reads one
on the original canonical top chain after forgetting its support. -/
theorem canonicalTopCycleChain_point_cocycle_evaluation
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n)
    (x : ComplexPoint X)
    (α : LinearMap.ker (((relativeChainFunctor ℚ).obj (pointComplementPair x)).sc (2 * n)).f.hom.dualMap)
    (hα : relativeCupDualClass ((relativeChainFunctor ℚ).obj (pointComplementPair x)) (2 * n) α =
      analyticPointLocalCoclass X n x) :
    relativeCochainToAbsolute ℚ (pointComplementPair x) (2 * n) α.1
      (canonicalTopCycleChain X n hX) = 1 := by
  let A := TopCat.of (ComplexPoint X)
  let K := rationalChains A
  let P := pointComplementPair x
  let φ := relativeDualCycleToAbsolute P (2 * n) α
  let E := (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso K (2 * n))).toLinearEquiv
  have hrep := shortCochainEvaluation_cycleObject (K.sc (2 * n)) φ (canonicalTopCycleLift X n hX)
  change (K.sc (2 * n)).linearDualHomologyEquiv
    ((K.sc (2 * n)).linearDual.moduleCatHomologyClass φ)
    ((K.homologyπ (2 * n)).hom (canonicalTopCycleLift X n hX)) =
      φ.1 (canonicalTopCycleChain X n hX) at hrep
  rw [canonicalTopCycleLift_class] at hrep
  have heval : cohomologyEquivDualHomology ℚ A (2 * n)
      (relativeCupDualClass K (2 * n) φ) (canonicalTopCycle X n hX) =
        φ.1 (canonicalTopCycleChain X n hX) := by
    change (K.sc (2 * n)).linearDualHomologyEquiv
      (E (E.symm ((K.sc (2 * n)).linearDual.moduleCatHomologyClass φ)))
      (canonicalTopCycle X n hX) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hrep
  have hc := relativeDualCycleToAbsolute_class P (2 * n) α
  have hn := cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ P (2 * n)
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) (2 * n) α) (canonicalTopCycle X n hX)
  have hnorm : relativeCohomologyEquivDualHomology ℚ P (2 * n)
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) (2 * n) α)
      ((relativeHomologyProjection ℚ P (2 * n)).hom (canonicalTopCycle X n hX)) = 1 := by
    rw [hα]
    change analyticPointLocalCoclassDual X n x
      (localOrientation A (2 * n) (canonicalTopCycle X n hX) x) = 1
    rw [canonicalTopCycle_localOrientation, analyticPointLocalCoclass_apply_complexLocalOrientation]
  exact heval.symm.trans ((congrArg (fun a => cohomologyEquivDualHomology ℚ A (2 * n)
    a (canonicalTopCycle X n hX)) hc.symm).trans (hn.trans hnorm))

end HodgeLean.Foundations.Motives
