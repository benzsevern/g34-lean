module

public import HodgeLean.Foundations.Motives.CorrespondenceDivisibleSheafificationStalk
public import HodgeLean.Foundations.Motives.CorrespondenceVectorSpaceDivisibility
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] chartFieldModule chartFieldTower

/-- Every stalk of an actual holomorphic form sheaf is an injective abelian group. -/
theorem holomorphicDeRhamSheaf_stalk_injective (X : Over (Spec ↧ℂ)) (d p : ℕ)
    [SmoothOfRelativeDimension d X.hom] (x : ComplexPoint X) :
    Injective (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0})
      (holomorphicDeRhamSheaf X d p).obj x) := by
  letI (U : (TopologicalSpace.Opens (ComplexPoint X))ᵒᵖ) :
      DivisibleBy ((holomorphicDeRhamPresheaf X d p).obj U) ℤ :=
    vectorSpaceIntegerDivision ℂ (HolomorphicForm X d U p)
  exact divisibleAdditivePresheaf_sheafification_stalk_injective
    (TopCat.of (ComplexPoint X)) (holomorphicDeRhamPresheaf X d p) x

end HodgeLean.Foundations.Motives
