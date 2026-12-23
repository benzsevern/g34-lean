module

public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyPullback
public import HodgeLean.Foundations.ComplexSheafSingular

@[expose] public section

/-! # The actual Hom-complex edge class in the derived category
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] analyticHasDerivedCategory

/-- The edge class has its literal integer-complex source normalization in the derived category. -/
theorem cohomologyClassToHypercohomology_derived (X : Over (Spec ↧ℂ))
    (S : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (n : ℤ)
    (x : CochainComplex.HomComplex.CohomologyClass
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) S n) :
    hypercohomologyDerivedEquiv X S n (cohomologyClassToHypercohomology X S n x) =
      DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle X).hom ≫
        Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
          x.toSmallShiftedHom.{1} := by
  change Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
    ((Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingle X).hom).comp x.toSmallShiftedHom (add_zero n)) = _
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
    ShiftedHom.mk₀_comp]

end HodgeLean.Foundations.Motives
