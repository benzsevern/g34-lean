module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.BoundaryFlatHelpers
public import HodgeLean.Adapters.CycleClassDivisorProduct4
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteDefs

@[expose] public section

/-! # Forgetting the supported sheaf comparison
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
open AlgebraicGeometry.ComplexPoint HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations
namespace AlgebraicGeometry.SingularCycles

set_option maxHeartbeats 400000

lemma supportedComparison_absolute (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (u : H_[S]^n(X; ℚ)) :
    singularToFieldCohomology ℚ X n
      (AlgebraicTopology.Singular.forgetSupport ℚ (TopCat.of (ComplexPoint X)) S n
        (ccm16_supportedComparison X S n u)) =
      ComplexPoint.forgetSupport ℚ X S n u := by
  rw [show AlgebraicTopology.Singular.forgetSupport ℚ (TopCat.of (ComplexPoint X)) S n
      (ccm16_supportedComparison X S n u) =
      rationalCohomologyLinearEquivSingular X n (ComplexPoint.forgetSupport ℚ X S n u)
    from ccm16_supportedComparison_forget X S n u]
  exact singularToFieldCohomology_rationalCohomologyLinearEquivSingular X n _

end AlgebraicGeometry.SingularCycles

namespace AlgebraicGeometry.SingularCycles

/-- The analytic support of the retained algebraic cycle.
Source: Fulton, Intersection Theory, second edition, §19.1. -/
def absoluteClosedSupport (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] (b : X.left →₀ ℚ) : Closeds (ComplexPoint X) :=
  ⟨a3b4_cycleSupport X.hom (collectedCycle b),
    a3b4a_classSupport_isClosed X.hom (collectedCycle b)⟩

lemma component_le_absoluteClosedSupport (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (b : X.left →₀ ℚ) (x : b.support) :
    cycleComponentAnalyticClosedSupport X x ≤ absoluteClosedSupport X b := by
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨x, (boundary_collected_support b x).mpr x.2, ha⟩

end AlgebraicGeometry.SingularCycles
