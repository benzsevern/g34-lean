module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalLocalOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceTopHomologyRank

@[expose] public section

/-! # Exact detection of arbitrary top cycles at one analytic point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Localization at one actual analytic point detects every rational top
homology class, including zero and arbitrary scalar multiples.
Source: Hatcher, Algebraic Topology, Theorem 3.26. -/
theorem topCycle_localOrientation_injective (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n)
    (x : ComplexPoint X) :
    Function.Injective (fun c : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n) =>
      localOrientation (TopCat.of (ComplexPoint X)) (2 * n) c x) := by
  letI : FiniteDimensional ℚ (Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)) :=
    finbetti_finiteHomology_of_compact (Fin (dim X.left) → ℂ) (2 * n)
  have hmultiple := (finrank_eq_one_iff_of_nonzero'
    (canonicalTopCycle X n hX) (canonicalTopCycle_spec X n hX).1).mp
      (top_singular_homology_finrank X n hX)
  intro u v huv
  obtain ⟨a, rfl⟩ := hmultiple u
  obtain ⟨b, rfl⟩ := hmultiple v
  have hsm (c : ℚ) :
      localOrientation (TopCat.of (ComplexPoint X)) (2 * n)
          (c • canonicalTopCycle X n hX) x =
        c • localOrientation (TopCat.of (ComplexPoint X)) (2 * n)
          (canonicalTopCycle X n hX) x :=
    (relativeHomologyProjection ℚ (pointComplementPair x) (2 * n)).hom.map_smul c _
  dsimp only at huv
  rw [hsm, hsm, canonicalTopCycle_localOrientation] at huv
  have hab : a = b :=
    (analyticPointLocalCoclass_apply_smul_complexLocalOrientation X n x a).symm.trans
      ((congrArg (analyticPointLocalCoclassDual X n x) huv).trans
        (analyticPointLocalCoclass_apply_smul_complexLocalOrientation X n x b))
  rw [hab]

#print axioms topCycle_localOrientation_injective
end HodgeLean.Foundations.Motives
