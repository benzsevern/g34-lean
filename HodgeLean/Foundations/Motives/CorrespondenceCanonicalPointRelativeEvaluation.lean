module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopCycle
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse

@[expose] public section

/-! # Actual point-relative normalization of the canonical top cycle
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original normalized relative point class evaluates to one on the
actual localization of the trace-normalized canonical top cycle.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.1. -/
theorem canonicalTopCycle_relative_point_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (x : X.left)
    (hx : Order.coheight x = n)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * n))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) n β) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * n) β
      ((relativeHomologyProjection ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
          (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ)
        (2 * n)).hom (canonicalTopCycle X n hX)) = 1 := by
  have he : cupComparison X (2 * n) (cycleComponentSheafClass X x hx) =
      relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
          (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ)
        (2 * n) β := by
    let (U : TopologicalSpace.Opens (ComplexPoint X)) : ParacompactSpace U :=
      openParacompactSpace X U
    apply (spec_singularToFieldCohomology_bijective ℚ X (2 * n)).injective
    rw [singularToFieldCohomology_cupComparison]
    exact (normalized_prime_absolute_field_comparison X n x hx β hβ).symm
  rw [← cohomologyEquivDualHomology_relativeCohomologyToAbsolute, ← he]
  exact ((canonicalTopCycle_spec X n hX).2 (cycleComponentSheafClass X x hx)).trans
    (trace_point_normalization X n hX x hx)

#print axioms canonicalTopCycle_relative_point_evaluation
end HodgeLean.Foundations.Motives
