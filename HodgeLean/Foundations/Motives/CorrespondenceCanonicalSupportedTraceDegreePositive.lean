module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceDegree

@[expose] public section

/-! # Actual positive supported traces in retained total degrees
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives

/-- The original indexed trace in positive output degree is the original
positive supported trace on the degree-transported original input.
Source: Hatcher, Algebraic Topology, §3.2, relative slant products. -/
theorem canonicalSupportedProductTraceDegree_positive
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (q m : ℕ) (hm : 2 * n + (q + 1) = m)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) m) :
    canonicalSupportedProductTraceDegree X n hX hn Y T S hTS (q + 1) m hm β =
      canonicalSupportedProductTracePositive X n hX hn Y T S hTS q (hm.symm ▸ β) := by
  subst m
  rfl

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + 1)) :
    canonicalSupportedProductTraceDegree X n hX hn Y T S hTS 1 (2 * n + 1) rfl β =
      canonicalSupportedProductTracePositive X n hX hn Y T S hTS 0 β := rfl

end HodgeLean.Foundations.Motives
