module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneRelativeClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.Purity

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual relative logarithmic class is the positive normalized real normal coclass for the retained standard generator.
Source: Voisin I, Theorem 11.31; HodgeConjecture normalizedRelativeCoclass_unique. -/
theorem normalPlaneRelativeLogarithmicClass_eq_normalizedCoclass :
    normalPlaneRelativeLogarithmicClass = normalizedRelativeCoclass
      (standardLocalClass ℚ 2) (standardLocalClass_ne_zero_of_pos 2 (by decide)) := by
  exact normalizedRelativeCoclass_unique (standardLocalClass_ne_zero_of_pos 2 (by decide))
    (span_standardLocalClass_add_two_eq_top 0) _
    normalPlaneRelativeLogarithmicClass_normalization

#print axioms normalPlaneRelativeLogarithmicClass_eq_normalizedCoclass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
