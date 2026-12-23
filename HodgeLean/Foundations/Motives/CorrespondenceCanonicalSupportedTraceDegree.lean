module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceComparison
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceZero
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegree

@[expose] public section

/-! # The specified supported trace in an explicitly indexed degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original canonical supported slant with its actual total-degree
transport, retaining any specified output degree. -/
def canonicalSupportedProductTraceDegree
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (k m : ℕ) (hm : 2 * n + k = m) :
    RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) m →ₗ[ℚ]
      RelativeCohomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) k := by
  subst m
  cases k with
  | zero => exact canonicalSupportedProductTraceZero X n hX hn Y T S hTS
  | succ q => exact canonicalSupportedProductTracePositive X n hX hn Y T S hTS q

/-- Forgetting support of this specified lift gives the original singular
product trace with exactly the original total-degree transport. -/
theorem canonicalSupportedProductTraceDegree_toAbsolute
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (k m : ℕ) (hm : 2 * n + k = m)
    (hfinite : ∀ i : ℕ, Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (ComplexPoint X)) i))
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) m) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := Y) Sᶜ) k
        (canonicalSupportedProductTraceDegree X n hX hn Y T S hTS k m hm β) =
      singularProductTraceDegree (TopCat.of (ComplexPoint X)) Y hfinite (2 * n) k m hm
        ((trace X n).comp (cupComparison X (2 * n)).symm.toLinearMap)
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) m β) := by
  subst m
  cases k with
  | zero =>
    exact canonicalSupportedProductTraceZero_toSingularProductTrace X n hX hn Y T S
      hTS hfinite β
  | succ q =>
    exact canonicalSupportedProductTracePositive_toSingularProductTrace X n hX hn Y T S
      hTS q hfinite β

end HodgeLean.Foundations.Motives
