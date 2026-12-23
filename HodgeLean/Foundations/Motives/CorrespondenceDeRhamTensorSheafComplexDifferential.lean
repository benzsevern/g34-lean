module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorSheafComplex

@[expose] public section

/-! # Differential of the sheafified actual tensor complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The differential of the actual sheafified total tensor complex is the sheafified differential. -/
theorem holomorphicDeRhamTensorSheafComplex_d (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (n : ℕ) :
    (holomorphicDeRhamTensorSheafComplex X d).d n (n + 1) =
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        AddCommGrpCat).map ((holomorphicDeRhamTensorPresheafComplex X d).d n (n + 1)) := by
  simp only [holomorphicDeRhamTensorSheafComplex, CochainComplex.of_d]

end HodgeLean.Foundations.Motives
