/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: HodgeConjecture, https://github.com/Paul-Lez/HodgeConjecture
Commit: 2ead713179628a3c738197d5996f51c8a9c886ac
File: HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean
  Copyright 2026 The Formal Conjectures Authors.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.RealDefs.Filtration

@[expose] public section

/-! # Actual single-sheaf hypercohomology and the fixed sheaf cohomology groups -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingleSheaf
attribute [local instance] analyticHasDerivedCategory
variable (X : Over (Spec ↧ℂ))
local instance siteHasDerivedCategory : HasDerivedCategory
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat.{0}) :=
  analyticHasDerivedCategory X

/-- The actual source comparison from the fixed integer single complex to the hypercohomology source. -/
def integerComparison :=
  Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
    (constantIntegerSheafComplexIntIsoSingleULift X).hom
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)

/-- Hypercohomology of an actual sheaf concentrated in degree zero is its fixed sheaf cohomology.
Source: Weibel, An Introduction to Homological Algebra, §5.7, hypercohomology. -/
def cohomologyEquiv (F : AnalyticAdditiveSheaf X) (n : ℕ) :
    Hypercohomology X ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj F) n ≃+
      Sheaf.H.{0} F n where
  toEquiv :=
    (Localization.SmallShiftedHom.precompEquiv.{1} (W := analyticQuasiIsomorphisms X)
      (constantIntegerSheafComplexIntIsoSingleULift X).hom
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (a := (n : ℤ))).symm.trans
      (Localization.SmallShiftedHom.chgUniv.{0, 1})
  map_add' α β := by
    apply Abelian.Ext.ext
    rw [Abelian.Ext.add_hom]
    show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          ((integerComparison X).comp (α + β) (add_zero (n : ℤ)))) =
      Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          ((integerComparison X).comp α (add_zero (n : ℤ)))) +
      Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          ((integerComparison X).comp β (add_zero (n : ℤ))))
    simp only [Localization.SmallShiftedHom.equiv_chgUniv,
      Localization.SmallShiftedHom.equiv_comp, hypercohomologyEquiv_add, ShiftedHom.comp_add]

/-- The actual single-sheaf comparison is given by the retained source comparison in the derived category. -/
theorem cohomologyEquiv_hom (F : AnalyticAdditiveSheaf X) (n : ℕ)
    (a : Hypercohomology X ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj F) n) :
    (cohomologyEquiv X F n a).hom =
      Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        ((integerComparison X).comp a (add_zero (n : ℤ))) := by
  show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (Localization.SmallShiftedHom.chgUniv.{0}
        ((integerComparison X).comp a (add_zero (n : ℤ)))) = _
  exact Localization.SmallShiftedHom.equiv_chgUniv DerivedCategory.Q _

#print axioms cohomologyEquiv
#print axioms cohomologyEquiv_hom
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingleSheaf
