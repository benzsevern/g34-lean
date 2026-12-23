module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorSheafInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorVanishing

@[expose] public section

/-! # Integer-degree support of the actual filtered holomorphic tensor source
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual sheafified integer tensor source vanishes below the sum of the two form cutoffs. -/
theorem filteredHolomorphicDeRhamTensorSheafComplexInt_isZero_X
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (p q : ℕ) (n : ℤ) (hn : n < ((p + q : ℕ) : ℤ)) :
    IsZero ((filteredHolomorphicDeRhamTensorSheafComplexInt X d p q).X n) := by
  let K := (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
    (filteredHolomorphicDeRhamTensorPresheafComplex X d p q)
  change IsZero ((K.extend ComplexShape.embeddingUpNat).X n)
  by_cases hneg : n < 0
  · apply K.isZero_extend_X ComplexShape.embeddingUpNat n
    intro i hi
    change (i : ℤ) = n at hi
    omega
  · have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
      change (n.toNat : ℤ) = n
      omega
    have hm : n.toNat < p + q := by omega
    have hK : IsZero (K.X n.toNat) :=
      (additiveSheafificationFunctor (TopCat.of (ComplexPoint X))).map_isZero
        (filteredHolomorphicDeRhamTensorPresheafComplex_isZero_X X d p q n.toNat hm)
    exact hK.of_iso (K.extendXIso ComplexShape.embeddingUpNat he)

end HodgeLean.Foundations.Motives
