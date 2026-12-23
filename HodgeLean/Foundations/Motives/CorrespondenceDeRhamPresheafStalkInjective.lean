module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationStalkIso

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Every actual holomorphic form presheaf stalk is an injective abelian group. -/
theorem holomorphicDeRhamPresheaf_stalk_injective (X : Over (Spec ↧ℂ)) (d p : ℕ)
    [SmoothOfRelativeDimension d X.hom] (x : ComplexPoint X) :
    Injective ((additivePresheafStalkFunctor (TopCat.of (ComplexPoint X)) x).obj
      (holomorphicDeRhamPresheaf X d p)) :=
  Injective.of_iso
    ((additiveSheafificationStalkIso (TopCat.of (ComplexPoint X)) x).app
      (holomorphicDeRhamPresheaf X d p)).symm
    (holomorphicDeRhamSheaf_stalk_injective X d p x)

end HodgeLean.Foundations.Motives
