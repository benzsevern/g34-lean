module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalSectionsNegative
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyEquality

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The degree-zero cycle class map of an extended nonnegative sheaf complex is injective. -/
theorem extendedGlobalSections_homologyπ_zero_injective (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) :
    Function.Injective ((TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).homologyπ (0 : ℤ)) := by
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  intro z w h
  obtain ⟨x, hx⟩ := (additiveComplex_homologyπ_eq_iff_boundary G (-1) 0
    (by change (-1 : ℤ) + 1 = 0; omega) z w).mp h
  have hto : G.toCycles (-1) 0 = 0 :=
    (extendedGlobalSections_isZero_X_negative Y I (-1) (by omega)).eq_of_src _ _
  rw [hto] at hx
  change (0 : G.cycles 0) = z - w at hx
  exact sub_eq_zero.mp hx.symm

end HodgeLean.Foundations.Motives
