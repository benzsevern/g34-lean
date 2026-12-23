module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralResolutionGlobalSections

@[expose] public section

/-! Integral constant-sheaf cohomology computed by the fixed injective resolution. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The fixed integral resolution computes the actual integral constant-sheaf cohomology.
Source: Bredon, Sheaf Theory, second edition, II.4 and III.1. -/
def resolutionCohomologyEquiv (X : TopCat.{0}) (n : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X
        (AddCommGrpCat.of ℤ)).cochainComplex).homology (n : ℤ) ≃+
      Sheaf.H ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of ℤ)) n :=
  (HomologicalComplex.homologyMapIso
    (HodgeLean.Topology.RationalSheafComparison.integerHomComplexIso X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X
        (AddCommGrpCat.of ℤ)).cochainComplex) (n : ℤ)).symm.addCommGroupIsoToAddEquiv |>.trans
    ((CochainComplex.HomComplex.homologyAddEquiv _ _ (n : ℤ)).trans
      (TopCat.Sheaf.ambientConstantInjectiveResolution X
        (AddCommGrpCat.of ℤ)).extAddEquivCohomologyClass.symm)

#print axioms resolutionCohomologyEquiv
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
