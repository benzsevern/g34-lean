module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs

@[expose] public section

/-! # Relative degree transport
-/
noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace HodgeLean.RealDefs
theorem a3b5_relativeMap_cast {P Q : TopPair.{0}} (f : P ⟶ Q)
    {m n : ℕ} (h : m = n) (z : RelativeCohomology ℚ Q m) :
    relativeCohomologyMap ℚ n f (h ▸ z) = h ▸ relativeCohomologyMap ℚ m f z := by
  subst n
  rfl


theorem a3b5_supportedComparison_cup_cast (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S T : Closeds (ComplexPoint X)) (m n k : ℕ) (h : m + n = k)
    (a : H_[S]^m(X; ℚ)) (b : H_[T]^n(X; ℚ)) :
    ccm16_supportedComparison X (S ⊓ T) k (h ▸ ccm16_supportedCup X S T m n a b) =
      h ▸ ccm15_relativeCup (TopCat.of (ComplexPoint X)) S T m n
        (ccm16_supportedComparison X S m a) (ccm16_supportedComparison X T n b) := by
  subst k
  simp [ccm16_supportedCup]

end HodgeLean.Adapters
