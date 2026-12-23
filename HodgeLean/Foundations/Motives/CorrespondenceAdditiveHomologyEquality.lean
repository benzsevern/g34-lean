module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyKernel

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Two actual cocycles represent the same cohomology class exactly when their difference is a boundary. -/
theorem additiveComplex_homologyπ_eq_iff_boundary
    (K : CochainComplex AddCommGrpCat.{0} ℤ) (i n : ℤ)
    (hin : (ComplexShape.up ℤ).Rel i n) (z w : K.cycles n) :
    K.homologyπ n z = K.homologyπ n w ↔ ∃ x : K.X i, K.toCycles i n x = z - w := by
  rw [← additiveComplex_homologyπ_eq_zero_iff_boundary K i n hin (z - w)]
  change (K.homologyπ n).hom z = (K.homologyπ n).hom w ↔ (K.homologyπ n).hom (z - w) = 0
  rw [map_sub, sub_eq_zero]

end HodgeLean.Foundations.Motives
