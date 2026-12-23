module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual sheafification unit, applied degreewise to an additive presheaf complex. -/
def additivePresheafComplexSheafificationUnit (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) :
    K ⟶ ((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj
      ((additiveSheafificationComplexFunctor Y).obj K) :=
  (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat).unit (.up ℕ)).app K

end HodgeLean.Foundations.Motives
