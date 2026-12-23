module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneClass
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.CochainOpenCone

@[expose] public section

/-! The positive cone boundary from actual raw one-cohomology to relative singular cohomology. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Extend an actual degree-one raw class to integer grading, include it positively in the restriction cone, and use the fixed cone-to-relative comparison.
Source: Bredon, Sheaf Theory, III.1; HodgeConjecture openRawSingularRestrictionConeCohomologyEquivRelative. -/
def rawOneRelativeBoundary (T : TopCat.{0}) {U V : Opens T} (i : U ⟶ V) :
    (openRawSingularCochainComplex ℚ T U).homology 1 ⟶
      AddCommGrpCat.of (RelativeCohomology ℚ (openInclusionPair T i) 2) :=
  ((openRawSingularCochainComplex ℚ T U).extendHomologyIso
    ComplexShape.embeddingUpNat (j := 1) (j' := (2 : ℤ) - 1) rfl).inv ≫
    HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.inr (HomologicalComplex.extendMap
        (openRawSingularRestriction ℚ T i) ComplexShape.embeddingUpNat)) ((2 : ℤ) - 1) ≫
    AddCommGrpCat.ofHom (openRawSingularRestrictionConeCohomologyEquivRelative ℚ T i 2).toAddMonoidHom

#print axioms rawOneRelativeBoundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
