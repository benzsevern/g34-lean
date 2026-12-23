module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PairConeDerivedBoundary
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

@[expose] public section

/-! Actual extension classes under a K-injective cocycle comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual extension class followed by a graded coefficient cocycle is represented by the quotient cocycle of an actual lift with its degree-dependent sign.
Source: Mathlib ShortComplex.ShortExact.extClass_hom and DerivedCategory.descShortComplex_triangleOfSESδ; Weibel, An Introduction to Homological Algebra, §3.4. -/
theorem extClass_lift_cocycle
    {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] [HasDerivedCategory C]
    (S : ShortComplex C) (hS : S.ShortExact)
    (I : CochainComplex C ℤ) [I.IsKInjective] (n : ℤ)
    (b : Cochain ((CochainComplex.singleFunctor C 0).obj S.X₂) I n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj S.X₁) I n)
    (w : Cocycle ((CochainComplex.singleFunctor C 0).obj S.X₃) I (n + 1))
    (hz : (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)).comp b
      (zero_add n) = z.1)
    (hw : δ n (n + 1) b =
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)).comp w.1 (zero_add (n + 1))) :
    kInjectiveDerivedHomAddEquivCohomologyClass
      ((CochainComplex.singleFunctor C 0).obj S.X₃) I (n + 1)
      (hS.extClass.hom.comp
        (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) rfl) =
      CohomologyClass.mk ((n + 1).negOnePow • w) := by
  let K := CochainComplex.singleFunctor C 0
  let T := S.map K
  have hT : T.ShortExact := hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)
  let q : mappingCone T.f ⟶ K.obj S.X₃ := mappingCone.descShortComplex T
  haveI : QuasiIso q := mappingCone.quasiIso_descShortComplex hT
  haveI : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := q)).mpr inferInstance
  let E := kInjectiveDerivedHomAddEquivCohomologyClass (K.obj S.X₃) I (n + 1)
  let H := kInjectiveDerivedHomAddEquivCohomologyClass (mappingCone T.f) I (n + 1)
  let e := hS.extClass.hom.comp
    (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) rfl
  have hbase : DerivedCategory.Q.map q ≫ hS.extClass.hom =
      ShiftedHom.map (mappingCone.triangle T.f).mor₃ DerivedCategory.Q := by
    rw [hS.extClass_hom]
    exact DerivedCategory.descShortComplex_triangleOfSESδ hT
  have hroof : DerivedCategory.Q.map q ≫ e =
      ShiftedHom.map
        (ShiftedHom.comp (mappingCone.triangle T.f).mor₃ (Cocycle.equivHomShift.symm z) rfl)
        DerivedCategory.Q := by
    rw [ShiftedHom.map_comp]
    dsimp only [e, ShiftedHom.comp]
    simp only [← Category.assoc, hbase]
    rfl
  have hl : H (DerivedCategory.Q.map q ≫ e) =
      CohomologyClass.mk (pairConeBoundaryCocycle T.f z) := by
    rw [hroof]
    exact pairConeBoundaryCocycle_derived T.f z
  have hr : H (DerivedCategory.Q.map q ≫ E.symm (CohomologyClass.mk ((n + 1).negOnePow • w))) =
      CohomologyClass.mk (((n + 1).negOnePow • w).precomp q) := by
    rw [kInjectiveDerivedHomAddEquivCohomologyClass_precomp,
      E.apply_symm_apply, precompClass_mk]
  have hsmul : ((n + 1).negOnePow • w).precomp q =
      (n + 1).negOnePow • (w.precomp q) := by
    apply Cocycle.ext
    change (Cochain.ofHom q).comp ((n + 1).negOnePow • w.1) (zero_add (n + 1)) =
      (n + 1).negOnePow • ((Cochain.ofHom q).comp w.1 (zero_add (n + 1)))
    exact Cochain.comp_units_smul (Cochain.ofHom q) (n + 1).negOnePow w.1 (zero_add (n + 1))
  have hm : CohomologyClass.mk (pairConeBoundaryCocycle T.f z) =
      CohomologyClass.mk (((n + 1).negOnePow • w).precomp q) := by
    rw [hsmul]
    exact pairConeBoundaryCocycle_lift_class T I n b z w hz hw
  apply E.symm.injective
  rw [E.symm_apply_apply]
  apply (cancel_epi (DerivedCategory.Q.map q)).mp
  apply H.injective
  exact hl.trans (hm.trans hr.symm)

#print axioms extClass_lift_cocycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
