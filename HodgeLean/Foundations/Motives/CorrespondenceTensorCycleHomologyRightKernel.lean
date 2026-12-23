module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorCycleHomologyRightToCycles
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalHomologyZero
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyKernel

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor class map kills every right cocycle with zero cohomology class. -/
theorem additiveSheafTensorGlobalCycleHomologyBilinear_right_kernel (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ))
    (hw : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).homologyπ (q : ℤ) w = 0) :
    additiveSheafTensorGlobalCycleHomologyBilinear Y I J p q z w = 0 := by
  cases q with
  | zero =>
      let G := TopCat.Sheaf.globalSectionsComplexInt Y (J.extend ComplexShape.embeddingUpNat)
      have h0 : G.homologyπ 0 (0 : G.cycles 0) = 0 := map_zero (G.homologyπ 0).hom
      have hw0 : w = 0 := extendedGlobalSections_homologyπ_zero_injective Y J (hw.trans h0.symm)
      subst w
      exact map_zero (additiveSheafTensorGlobalCycleHomologyBilinear Y I J p 0 z)
  | succ q =>
      let G := TopCat.Sheaf.globalSectionsComplexInt Y (J.extend ComplexShape.embeddingUpNat)
      obtain ⟨x, hx⟩ := (additiveComplex_homologyπ_eq_zero_iff_boundary G (q : ℤ)
        ((q + 1 : ℕ) : ℤ)
        (by change (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ); simp) w).mp hw
      rw [← hx]
      exact additiveSheafTensorGlobalCycleHomologyBilinear_toCycles_right Y I J p q z x

end HodgeLean.Foundations.Motives
