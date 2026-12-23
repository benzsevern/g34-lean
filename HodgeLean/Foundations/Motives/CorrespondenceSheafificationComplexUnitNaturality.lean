module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexSheafificationUnit

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Naturality of the actual degreewise sheafification unit on presheaf complexes. -/
theorem additivePresheafComplexSheafificationUnit_naturality (Y : TopCat.{0})
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ} (f : K ⟶ L) :
    additivePresheafComplexSheafificationUnit Y K ≫
      ((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).map
        ((additiveSheafificationComplexFunctor Y).map f) =
    f ≫ additivePresheafComplexSheafificationUnit Y L := by
  exact (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat).unit
      (.up ℕ)).naturality f |>.symm

end HodgeLean.Foundations.Motives
