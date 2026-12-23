module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorCycleHomologyLeftToCycles
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalHomologyZero
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyKernel

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor class map kills every left cocycle with zero cohomology class. -/
theorem additiveSheafTensorGlobalCycleHomologyBilinear_left_kernel (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ))
    (hz : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).homologyπ (p : ℤ) z = 0) :
    additiveSheafTensorGlobalCycleHomologyBilinear Y I J p q z w = 0 := by
  cases p with
  | zero =>
      let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
      have h0 : G.homologyπ 0 (0 : G.cycles 0) = 0 := map_zero (G.homologyπ 0).hom
      have hz0 : z = 0 := extendedGlobalSections_homologyπ_zero_injective Y I (hz.trans h0.symm)
      subst z
      exact congrArg (fun f => f w) (map_zero (additiveSheafTensorGlobalCycleHomologyBilinear Y I J 0 q))
  | succ p =>
      let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
      obtain ⟨x, hx⟩ := (additiveComplex_homologyπ_eq_zero_iff_boundary G (p : ℤ)
        ((p + 1 : ℕ) : ℤ)
        (by change (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ); simp) z).mp hz
      rw [← hx]
      exact additiveSheafTensorGlobalCycleHomologyBilinear_toCycles_left Y I J p q x w

end HodgeLean.Foundations.Motives
