module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantNaturality
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonSectionTransport

@[expose] public section

/-! # Pulling back the literal integer generator of global sections
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation at the integer generator commutes with the canonical inverse image of sections. -/
theorem integerConstantHomSections_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : TopCat.Sheaf AddCommGrpCat Y)
    (g : (TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of ℤ) ⟶ I) :
    TopCat.Sheaf.integerConstantHomAddEquivGlobalSections
        ((TopCat.Sheaf.pullback AddCommGrpCat f).obj I)
        ((HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso f (AddCommGrpCat.of ℤ)).inv ≫
          (TopCat.Sheaf.pullback AddCommGrpCat f).map g) =
      (HodgeLean.Topology.RationalSheafComparison.globalInverseImageUnit f).app I
        (TopCat.Sheaf.integerConstantHomAddEquivGlobalSections I g) := by
  exact congrArg (fun h => h.hom (1 : ℤ))
    (HodgeLean.Topology.RationalSheafComparison.constantHomEquiv_pullback f (AddCommGrpCat.of ℤ) I g)

end HodgeLean.Foundations.Motives
