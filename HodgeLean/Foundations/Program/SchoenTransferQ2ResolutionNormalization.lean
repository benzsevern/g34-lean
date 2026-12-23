module

public import HodgeLean.Foundations.Program.SchoenTransferQ2IntegerNormalization
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonExt
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.AmbientInjectiveResolution

@[expose] public section

/-! Normalization of the chosen rational injective resolution. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 2000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace Opposite HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Program.Q2

variable (X : Over (Spec ↧ℂ))

local instance q2ResolutionHasDerivedCategory : HasDerivedCategory.{1} (AnalyticAdditiveSheaf X) :=
  HasDerivedCategory.standard _

local instance q2ResolutionHasExt : HasExt.{0} (AnalyticAdditiveSheaf X) :=
  inferInstance

/-- The constant hypercohomology equivalence retains both literal source isomorphisms. -/
theorem constantHypercohomology_hom (n : ℕ)
    (β : Hypercohomology X (constantFieldSheafComplexInt ℚ X) n) :
    Localization.SmallShiftedHom.equiv.{0} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (X := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).obj
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
          (AddCommGrpCat.of (ULift ℤ))))
      (Y := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).obj
        (constants (TopCat.of (ComplexPoint X)))) (m := (n : ℤ))
      (hypercohomologyAddEquivConstantCohomology ℚ X n β) =
    Localization.SmallShiftedHom.equiv.{1} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (((Localization.SmallShiftedHom.mk₀Inv.{1}
          (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantIntegerSheafComplexIntIsoSingleULift X).hom
          ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)).comp β (add_zero (n : ℤ))).comp
        (Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantFieldSheafComplexIntIsoSingle ℚ X).hom) (zero_add (n : ℤ))) := by
  change Localization.SmallShiftedHom.equiv.{0} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (Localization.SmallShiftedHom.chgUniv.{0} _) = _
  exact Localization.SmallShiftedHom.equiv_chgUniv _ _

/-- The resolution-to-Ext equivalence has the prescribed integer-source normalization. -/
theorem resolutionExt_hypercohomology
    (R : InjectiveResolution (C := AnalyticAdditiveSheaf X) (constants (TopCat.of (ComplexPoint X)))) (n : ℕ)
    (α : Sheaf.H.{0} (constants (TopCat.of (ComplexPoint X))) n) :
    Localization.SmallShiftedHom.equiv.{1} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (X := constantIntegerSheafComplexInt X) (Y := R.cochainComplex) (m := (n : ℤ))
      (hypercohomologyMap X ((constantFieldSheafComplexIntIsoSingle ℚ X).hom ≫ R.ι') n
        ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm α)) =
      (ShiftedHom.mk₀ (0 : ℤ) rfl
        ((DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)).map
          (constantIntegerSheafComplexIntIsoSingleULift X).hom)).comp
        ((Localization.SmallShiftedHom.equiv.{0} (analyticQuasiIsomorphisms X)
          (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
          (X := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).obj
            ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
              (AddCommGrpCat.of (ULift ℤ))))
          (Y := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).obj
            (constants (TopCat.of (ComplexPoint X)))) (m := (n : ℤ)) α).comp (ShiftedHom.mk₀ (0 : ℤ) rfl
          ((DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)).map R.ι')) (zero_add (n : ℤ)))
        (add_zero (n : ℤ)) := by
  have H := constantHypercohomology_hom X n
    ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm α)
  rw [AddEquiv.apply_symm_apply] at H
  simp only [Localization.SmallShiftedHom.equiv_comp,
    Localization.SmallShiftedHom.equiv_mk₀Inv,
    Localization.SmallShiftedHom.equiv_mk₀,
    ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at H
  have H' := congrArg (fun t =>
    (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)).map
        (constantIntegerSheafComplexIntIsoSingleULift X).hom ≫ t ≫
      ((DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)).map R.ι')⟦(n : ℤ)⟧') H
  simp only [Localization.isoOfHom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc] at H'
  change Localization.SmallShiftedHom.equiv.{1} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (((hypercohomologyAddEquivConstantCohomology ℚ X n).symm α).comp
        (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          ((constantFieldSheafComplexIntIsoSingle ℚ X).hom ≫ R.ι')) (zero_add (n : ℤ))) = _
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀]
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
    Functor.map_comp, Category.assoc]
  exact H'.symm

end HodgeLean.Foundations.Program.Q2
