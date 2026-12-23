module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorSheafIntVanishing

@[expose] public section

/-! # Certified support for actual filtered tensor sheaf complexes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual integer tensor source is strictly supported above the sum of its two cutoffs. -/
instance filteredHolomorphicDeRhamTensorSheafComplexInt_isStrictlyGE
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    (filteredHolomorphicDeRhamTensorSheafComplexInt X d p q).IsStrictlyGE
      ((p + q : ℕ) : ℤ) where
  isZero n hn := filteredHolomorphicDeRhamTensorSheafComplexInt_isZero_X X d p q n
    ((ComplexShape.notMem_range_embeddingUpIntGE_iff ((p + q : ℕ) : ℤ) n).mp hn)

end HodgeLean.Foundations.Motives
