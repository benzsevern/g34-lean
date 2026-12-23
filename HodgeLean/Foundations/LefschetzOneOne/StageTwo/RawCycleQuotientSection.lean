module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawCycleSectionMap
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexPointFirstCyclesIso

@[expose] public section

/-! Raw singular cycles as sections of the actual zero-cochain quotient. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Transport actual raw cycles through the specified singular quotient isomorphism.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def rawCycleQuotientSectionMap (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    (U : Opens (ComplexPoint X)) :
    (openRawSingularCochainComplex ℚ (TopCat.of (ComplexPoint X)) U).cycles 1 ⟶
      (TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X)) U).obj
        (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).X₃ :=
  rawCycleSheafSectionMap (TopCat.of (ComplexPoint X)) U ≫
    (TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X)) U).map (complexPointFirstCyclesIso X).inv

/-- The quotient section retains the actual sheafified raw cocycle under the specified quotient map.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem rawCycleQuotientSectionMap_one (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    (U : Opens (ComplexPoint X)) :
    rawCycleQuotientSectionMap X U ≫
        (TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X)) U).map
          (singularQuotientToOne (TopCat.of (ComplexPoint X))) =
      (openRawSingularCochainComplex ℚ (TopCat.of (ComplexPoint X)) U).iCycles 1 ≫
        (openRawToSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X)) U).f 1 := by
  have h : (complexPointFirstCyclesIso X).hom ≫ kernel.ι
      (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) =
      singularQuotientToOne (TopCat.of (ComplexPoint X)) :=
    singularQuotientClosedOne_ι _
  have hi : (complexPointFirstCyclesIso X).inv ≫
      singularQuotientToOne (TopCat.of (ComplexPoint X)) =
      kernel.ι (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) := by
    rw [← h, Iso.inv_hom_id_assoc]
  rw [rawCycleQuotientSectionMap, Category.assoc, ← Functor.map_comp, hi,
    rawCycleSheafSectionMap_ι]

#print axioms rawCycleQuotientSectionMap
#print axioms rawCycleQuotientSectionMap_one
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
