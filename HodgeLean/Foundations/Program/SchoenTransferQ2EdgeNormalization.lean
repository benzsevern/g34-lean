module

public import HodgeLean.Foundations.Program.SchoenTransferQ2IntegerNormalization

@[expose] public section

/-! Homology and edge-map transport of integer generator normalization. -/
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

/-- The homology identification respects the integer lift. -/
theorem integerHomology_ulift (X : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ) (n : ℤ)
    (x : (TopCat.Sheaf.globalSectionsComplexInt X K).homology n) :
    HomologicalComplex.homologyMap
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X K).inv n x =
      HomologicalComplex.homologyMap
        (CochainComplex.HomComplex.precompMap
          ((CochainComplex.singleFunctor _ 0).map
            ((TopCat.Sheaf.constantFunctor X).map
              (show AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift ℤ) from
                (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv))) K) n
        (HomologicalComplex.homologyMap (integerHomComplexIso X K).inv n x) := by
  have H : (integerHomComplexIso X K).inv ≫
      CochainComplex.HomComplex.precompMap
        ((CochainComplex.singleFunctor _ 0).map
          ((TopCat.Sheaf.constantFunctor X).map
            (show AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift ℤ) from
              (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv))) K =
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X K).inv := by
    apply (cancel_mono (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X K).hom).mp
    rw [Category.assoc, integerHomComplexIso_ulift, Iso.inv_hom_id, Iso.inv_hom_id]
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) H
  rw [HomologicalComplex.homologyMap_comp] at h
  exact (ConcreteCategory.congr_hom h x).symm

section
variable (X : Over (Spec ↧ℂ))
local instance q2EdgeHasDerivedCategory : HasDerivedCategory.{1} (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _

/-- The legacy edge map uses the same integer-generator normalization as the resolution. -/
theorem edgeMap_integerNormalization (K : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
    (n : ℤ) (x : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) K).homology n) :
    HodgeLean.Foundations.globalSectionsToHypercohomology X K n x =
      (Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
        (constantIntegerSheafComplexIntIsoSingleULift X).hom).comp
        (CochainComplex.HomComplex.homologyAddEquiv _ K n
          (HomologicalComplex.homologyMap
            (integerHomComplexIso (TopCat.of (ComplexPoint X)) K).inv n x)).toSmallShiftedHom.{1}
        (add_zero n) := by
  change (Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingle X).hom).comp
      (CochainComplex.HomComplex.homologyAddEquiv _ K n
        (HomologicalComplex.homologyMap
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
            (TopCat.of (ComplexPoint X)) K).inv n x)).toSmallShiftedHom.{1} (add_zero n) = _
  let A := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).obj
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of (ULift ℤ)))
  let a : TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X)) ⟶ A :=
    (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).map
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
        (show AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift ℤ) from
          (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv))
  let y : (CochainComplex.HomComplex A K).homology n :=
    HomologicalComplex.homologyMap
      (integerHomComplexIso (TopCat.of (ComplexPoint X)) K).inv n x
  have Hh := CochainComplex.HomComplex.homologyAddEquiv_precompMap
    (C := AnalyticAdditiveSheaf X) a K n y
  have Hp := integerPrecompClass_localization.{1}
    (C := AnalyticAdditiveSheaf X) a n
    (CochainComplex.HomComplex.homologyAddEquiv A K n y)
  rw [integerHomology_ulift]
  change (Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingle X).hom).comp
      (CochainComplex.HomComplex.homologyAddEquiv _ K n
        (HomologicalComplex.homologyMap (CochainComplex.HomComplex.precompMap a K) n y)).toSmallShiftedHom.{1}
      (add_zero n) = _
  rw [Hh, Hp]
  rw [← Localization.SmallShiftedHom.comp_assoc (analyticQuasiIsomorphisms X)
    _ _ _ (zero_add (0 : ℤ)) (add_zero n) (by simp)]
  rw [← smallShiftedHomMkZero_comp X]
  rfl
end

end HodgeLean.Foundations.Program.Q2
