module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopCycleChain
public import HodgeLean.Foundations.Motives.CorrespondenceShortCochainCycleObject
public import HodgeLean.Foundations.Library.Singular.SingularDualCycle

@[expose] public section

/-! # Original trace normalization of the actual canonical top chain
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation of an original singular cocycle on the actual canonical top
chain is exactly the retained point-normalized trace of its original class.
Source: Hatcher, Algebraic Topology, §3.3, fundamental class and trace. -/
theorem canonicalTopCycleChain_cocycle_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (φ : Cocycle ℚ (TopCat.toSSet.obj (TopCat.of (ComplexPoint X))) (2 * n)) :
    φ.1 (canonicalTopCycleChain X n hX) =
      trace X n ((cupComparison X (2 * n)).symm
        (cohomologyClass (TopCat.of (ComplexPoint X)) (2 * n) φ)) := by
  let K := rationalChains (TopCat.of (ComplexPoint X))
  let t := singularDualCycle (TopCat.of (ComplexPoint X)) (2 * n) φ
  have he := shortCochainEvaluation_cycleObject (K.sc (2 * n)) t (canonicalTopCycleLift X n hX)
  change (K.sc (2 * n)).linearDualHomologyEquiv
    ((K.sc (2 * n)).linearDual.moduleCatHomologyClass t)
    ((K.homologyπ (2 * n)).hom (canonicalTopCycleLift X n hX)) =
      φ.1 (canonicalTopCycleChain X n hX) at he
  rw [canonicalTopCycleLift_class] at he
  have hs := congrArg (fun l => l (canonicalTopCycle X n hX))
    (cohomologyEvaluation_shortCochain (TopCat.of (ComplexPoint X)) (2 * n)
      ((K.sc (2 * n)).linearDual.moduleCatHomologyClass t))
  have ht := (canonicalTopCycle_spec X n hX).2
    ((cupComparison X (2 * n)).symm (cohomologyClass (TopCat.of (ComplexPoint X)) (2 * n) φ))
  rw [LinearEquiv.apply_symm_apply] at ht
  exact he.symm.trans (hs.symm.trans ht)

end HodgeLean.Foundations.Motives
