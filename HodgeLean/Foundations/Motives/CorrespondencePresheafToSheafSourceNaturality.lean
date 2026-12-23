module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexToSheaf
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationComplexUnitNaturality

@[expose] public section

/-! # Source naturality of the presheaf-to-sheaf comparison
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Precomposition of the sheafified source agrees with the original presheaf source map. -/
theorem additivePresheafComplexToSheaf_source_naturality (Y : TopCat.{0})
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : K ⟶ L) (u : (additiveSheafificationComplexFunctor Y).obj L ⟶ I) :
    additivePresheafComplexToSheaf Y K I ((additiveSheafificationComplexFunctor Y).map f ≫ u) =
      f ≫ additivePresheafComplexToSheaf Y L I u := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  change additivePresheafComplexSheafificationUnit Y K ≫
      R.map ((additiveSheafificationComplexFunctor Y).map f ≫ u) =
    f ≫ additivePresheafComplexSheafificationUnit Y L ≫ R.map u
  rw [R.map_comp, ← Category.assoc, additivePresheafComplexSheafificationUnit_naturality,
    Category.assoc]

end HodgeLean.Foundations.Motives
