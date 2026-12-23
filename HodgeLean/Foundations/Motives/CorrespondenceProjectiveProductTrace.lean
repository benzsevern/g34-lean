module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSingularCup
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegree
public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # Actual projective product trace from the literal singular product
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual singular product trace transported through the original cup
comparisons, using the original normalized top trace on the first factor.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3. -/
def projectiveProductTrace (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (nX q : ℕ) :
    HQ (gagam_product X Y) (2 * (nX + q)) →ₗ[ℚ] HQ Y (2 * q) := by
  have hfinite (r : ℕ) : Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) r) := by
    letI := (finbetti_finiteBetti X).finite r
    exact Module.Finite.of_surjective (cupComparison X r).toLinearMap
      (cupComparison X r).surjective
  exact (cupComparison Y (2 * q)).symm.toLinearMap.comp
    ((singularProductTraceDegree (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y))
      hfinite (2 * nX) (2 * q) (2 * (nX + q)) (by omega)
      ((trace X nX).comp (cupComparison X (2 * nX)).symm.toLinearMap)).comp
        (productSingularComparison X Y (2 * (nX + q))).toLinearMap)

end HodgeLean.Foundations.Motives
