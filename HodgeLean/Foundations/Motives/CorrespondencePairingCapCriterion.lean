module

public import HodgeLean.Foundations.Motives.CorrespondencePairingCapEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceCapEvaluationDuality
public import HodgeLean.RealDefs.FiniteBettiCompact

@[expose] public section

/-! # The actual cap map governing the retained complementary pairing
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Cap a rational cohomology class by a specified top homology class, using
the retained singular comparison and the explicit equality of total degrees.
Source: `singularCohomologyCap` and `cupComparison`. -/
def complementaryCap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hd : p + q = n)
    (w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)) :
    HQ X (2 * p) →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint X)) (2 * q) :=
  ((singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) (2 * p) (2 * q)).flip
    ((eqToIso (congrArg (fun m => Homology ℚ (TopCat.of (ComplexPoint X)) m)
      (show 2 * p + 2 * q = 2 * n by omega).symm)).hom w)).comp
        (cupComparison X (2 * p)).toLinearMap

/-- The retained pairing has unique representatives for every functional
exactly when its actual normalized top-class cap map is bijective. -/
theorem exists_pairing_cap_bijectivity_criterion (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n) :
    ∃ w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n), w ≠ 0 ∧
      (Function.Bijective (complementaryCap X n p q hd w) ↔
        ∀ l : HQ X (2 * q) →ₗ[ℚ] ℚ, ∃! a : HQ X (2 * p),
          ∀ b : HQ X (2 * q), pairing X n p q hd a b = l b) := by
  obtain ⟨w, hw, he⟩ := exists_pairing_cap_evaluation X n p q hX hd
  letI : FiniteDimensional ℚ (Homology ℚ (TopCat.of (ComplexPoint X)) (2 * q)) :=
    finbetti_finiteHomology_of_compact (Fin (TopologicalSpace.dim X.left) → ℂ) (2 * q)
  refine ⟨w, hw, ?_⟩
  let E := (cupComparison X (2 * q)).trans
    (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * q))
  have h := bijective_iff_unique_dual_evaluation E (complementaryCap X n p q hd w)
  have he' (a : HQ X (2 * p)) (b : HQ X (2 * q)) :
      E b (complementaryCap X n p q hd w a) = pairing X n p q hd a b :=
    (he a b).symm
  simpa only [he'] using h

#print axioms exists_pairing_cap_bijectivity_criterion
end HodgeLean.Foundations.Motives
