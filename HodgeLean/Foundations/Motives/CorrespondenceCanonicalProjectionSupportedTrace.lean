module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceDegree
public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveProductTraceIntegration

@[expose] public section

/-! # Original projection integration has the specified canonical supported lift
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In every output codimension the canonical relative slant, with its
retained normal evaluations, is a lift of the original adjoint projection. -/
theorem canonicalSupportedProductTraceDegree_projection_integration
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hnX : 0 < nX)
    (hq : q ≤ nY)
    (T : Set (ComplexPoint X × ComplexPoint Y)) (S : Set (ComplexPoint Y))
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
        (2 * (nX + q))) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint Y)) Sᶜ)
        (2 * q) (canonicalSupportedProductTraceDegree X nX hX hnX
          (TopCat.of (ComplexPoint Y)) T S hTS (2 * q) (2 * (nX + q))
          (by omega) β) =
      cupComparison Y (2 * q)
        (gysin (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y)
          (nX + nY) nY (nX + q) q hq (by omega)
          ((productSingularComparison X Y (2 * (nX + q))).symm
            (relativeCohomologyToAbsolute ℚ
              (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
              (2 * (nX + q)) β))) := by
  have hfinite (r : ℕ) : Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (ComplexPoint X)) r) := by
    letI := (finbetti_finiteBetti X).finite r
    exact Module.Finite.of_surjective (cupComparison X r).toLinearMap
      (cupComparison X r).surjective
  rw [canonicalSupportedProductTraceDegree_toAbsolute X nX hX hnX
    (TopCat.of (ComplexPoint Y)) T S hTS (2 * q) (2 * (nX + q))
    (by omega) hfinite]
  rw [← projectiveProductTrace_eq_projection_integration X Y nX nY q hX hY hq]
  unfold projectiveProductTrace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end HodgeLean.Foundations.Motives
