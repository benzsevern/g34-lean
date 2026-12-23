module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexSheafificationUnit

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- A map out of the actual sheafification induces the corresponding underlying presheaf complex map. -/
def additivePresheafComplexToSheaf (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I) :
    K ⟶ ((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj I :=
  additivePresheafComplexSheafificationUnit Y K ≫
    ((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).map f

end HodgeLean.Foundations.Motives
