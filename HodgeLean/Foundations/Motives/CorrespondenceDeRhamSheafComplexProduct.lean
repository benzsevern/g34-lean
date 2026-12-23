module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafComplexProduct
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorSheafComplexDifferential

@[expose] public section

/-! # Actual multiplication into the holomorphic de Rham sheaf complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Sheafification of actual multiplication gives a map into the original de Rham complex. -/
def holomorphicDeRhamSheafComplexProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    holomorphicDeRhamTensorSheafComplex X d ⟶ holomorphicDeRhamComplex X d where
  f n := (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    AddCommGrpCat).map (holomorphicDeRhamComplexProductComponent X d n)
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst j
    rw [holomorphicDeRhamComplex_d, holomorphicDeRhamTensorSheafComplex_d]
    let F := presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      AddCommGrpCat
    change F.map (holomorphicDeRhamComplexProductComponent X d i) ≫
        F.map (holomorphicDeRhamDifferential X d i) =
      F.map ((holomorphicDeRhamTensorPresheafComplex X d).d i (i + 1)) ≫
        F.map (holomorphicDeRhamComplexProductComponent X d (i + 1))
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun f => F.map f)
      (holomorphicDeRhamComplexProductComponent_differential X d i).symm

end HodgeLean.Foundations.Motives
