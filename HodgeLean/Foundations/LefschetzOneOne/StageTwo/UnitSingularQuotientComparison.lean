module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitRationalQuotient
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitRationalOneCochain
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientOneCochain

@[expose] public section

/-! The local normalized logarithmic quotient retains its actual singular one-cochain. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual logarithmic quotient class has exactly the descended singular one-cochain.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Bredon III.1. -/
theorem unitRationalQuotient_comp_one (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    unitRationalQuotient X ≫ singularQuotientToOne (TopCat.of (ComplexPoint X)) =
      unitRationalOneSheaf X := by
  letI := exponential_epi X
  apply (cancel_epi (exponential X)).mp
  rw [← Category.assoc, exponential_unitRationalQuotient, Category.assoc,
    singularZeroQuotient_comp_one, exponential_unitRationalOne]

#print axioms unitRationalQuotient_comp_one
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
