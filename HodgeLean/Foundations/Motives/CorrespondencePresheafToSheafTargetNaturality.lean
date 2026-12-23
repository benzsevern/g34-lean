module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexToSheaf

@[expose] public section

/-! # Target naturality of the presheaf-to-sheaf comparison
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Postcomposition of the sheaf target agrees with postcomposition of underlying presheaves. -/
theorem additivePresheafComplexToSheaf_target_naturality (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    {I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (u : (additiveSheafificationComplexFunctor Y).obj K ⟶ I) (f : I ⟶ J) :
    additivePresheafComplexToSheaf Y K J (u ≫ f) =
      additivePresheafComplexToSheaf Y K I u ≫
        ((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).map f := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  change additivePresheafComplexSheafificationUnit Y K ≫ R.map (u ≫ f) =
    (additivePresheafComplexSheafificationUnit Y K ≫ R.map u) ≫ R.map f
  rw [R.map_comp, Category.assoc]

end HodgeLean.Foundations.Motives
