module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceDegree

@[expose] public section

/-! # Actual terminal supported traces in retained total degrees
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives

/-- The original indexed trace in terminal output degree is the original
terminal supported trace on the degree-transported original input.
Source: Hatcher, Algebraic Topology, §3.2, relative slant products. -/
theorem canonicalSupportedProductTraceDegree_zero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (m : ℕ) (hm : 2 * n + 0 = m)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) m) :
    canonicalSupportedProductTraceDegree X n hX hn Y T S hTS 0 m hm β =
      canonicalSupportedProductTraceZero X n hX hn Y T S hTS (hm.symm ▸ β) := by
  subst m
  rfl

example := @canonicalSupportedProductTraceDegree_zero

end HodgeLean.Foundations.Motives
