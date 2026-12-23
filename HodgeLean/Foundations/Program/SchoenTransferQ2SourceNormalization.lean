module

public import HodgeLean.Foundations.Program.SchoenTransferQ2ResolutionNormalization
public import HodgeLean.Foundations.Program.SchoenTransferQ2EdgeNormalization

@[expose] public section

/-! Normalization of the actual smooth-source comparison. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace Opposite HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Program.Q2

variable (X : Over (Spec ↧ℂ))
local instance q2SourceHasDerivedCategory : HasDerivedCategory.{1} (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
local instance q2SourceHasExt : HasExt.{0} (AnalyticAdditiveSheaf X) := inferInstance

/-- The integer-indexed augmentation retains the constant-single-complex isomorphism. -/
theorem rationalInjectiveAugmentation_single :
    ambientRationalInjectiveAugmentation X =
      (constantFieldSheafComplexIntIsoSingle ℚ X).hom ≫
        (resolution (TopCat.of (ComplexPoint X))).ι' := by
  dsimp only [ambientRationalInjectiveAugmentation, InjectiveResolution.ι',
    constantFieldSheafComplexIntIsoSingle]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

/-- The chosen resolution cohomology map agrees with the legacy edge map. -/
theorem resolutionCohomologyEquiv_edge (n : ℕ)
    (x : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (resolution (TopCat.of (ComplexPoint X))).cochainComplex).homology (n : ℤ)) :
    hypercohomologyMap X (ambientRationalInjectiveAugmentation X) n
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (resolutionCohomologyEquiv (TopCat.of (ComplexPoint X)) n x)) =
      HodgeLean.Foundations.globalSectionsToHypercohomology X
        (resolution (TopCat.of (ComplexPoint X))).cochainComplex n x := by
  apply (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
    (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))).injective
  let i : constantFieldSheafComplexInt ℚ X ⟶
      (resolution (TopCat.of (ComplexPoint X))).cochainComplex :=
    ambientRationalInjectiveAugmentation X
  have hi : i = (constantFieldSheafComplexIntIsoSingle ℚ X).hom ≫
      (resolution (TopCat.of (ComplexPoint X))).ι' := rationalInjectiveAugmentation_single X
  change Localization.SmallShiftedHom.equiv.{1} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (hypercohomologyMap X i n
        ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
          (resolutionCohomologyEquiv (TopCat.of (ComplexPoint X)) n x))) =
    Localization.SmallShiftedHom.equiv.{1} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X))
      (HodgeLean.Foundations.globalSectionsToHypercohomology X
        (resolution (TopCat.of (ComplexPoint X))).cochainComplex n x)
  rw [hi,
    resolutionExt_hypercohomology X (resolution (TopCat.of (ComplexPoint X))) n
      (resolutionCohomologyEquiv (TopCat.of (ComplexPoint X)) n x),
    edgeMap_integerNormalization X _ (n : ℤ) x]
  simp only [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀]
  apply congrArg (fun t =>
    (ShiftedHom.mk₀ (0 : ℤ) rfl
      ((DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)).map
        (constantIntegerSheafComplexIntIsoSingleULift X).hom)).comp t (add_zero (n : ℤ)))
  let R := resolution (TopCat.of (ComplexPoint X))
  let A := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
    (AddCommGrpCat.of (ULift ℤ))
  let c : CochainComplex.HomComplex.CohomologyClass
      ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) (0 : ℤ)).obj A)
      R.cochainComplex (n : ℤ) :=
    CochainComplex.HomComplex.homologyAddEquiv _ _ (n : ℤ)
      (HomologicalComplex.homologyMap
        (integerHomComplexIso (TopCat.of (ComplexPoint X)) R.cochainComplex).inv (n : ℤ) x)
  change (Abelian.Ext.hom.{1, 0} (C := AnalyticAdditiveSheaf X)
      ((R.extEquivCohomologyClass.{0} (X := A) (n := n)).symm c)).comp
      (ShiftedHom.mk₀ (0 : ℤ) rfl
        ((DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)).map R.ι')) (zero_add (n : ℤ)) =
    Localization.SmallShiftedHom.equiv.{1} (analyticQuasiIsomorphisms X)
      (DerivedCategory.Q.{1} (C := AnalyticAdditiveSheaf X)) c.toSmallShiftedHom.{1}
  obtain ⟨z, hz⟩ := c.mk_surjective
  rw [← hz, CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk]
  exact resolutionClass_hom_augmentation R z

/-- The actual singular-resolution lift preserves the integer-indexed coefficient augmentation. -/
theorem singularInjective_augmentation
    (hX : ∀ (x : ComplexPoint X) (U : Opens (ComplexPoint X)), x ∈ U →
      ∃ V : Opens (ComplexPoint X), x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) :
    constantsToSingularCochainComplexInt X ℚ ≫
      (show singularCochainSheafComplexInt X ℚ ⟶ ambientRationalInjectiveComplex X from
        AlgebraicTopology.Singular.singularToConstantInjectiveComplex
          (TopCat.of (ComplexPoint X)) hX) =
      ambientRationalInjectiveAugmentation X := by
  change HomologicalComplex.extendMap
      (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℚ
        (TopCat.of (ComplexPoint X))) ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap
        (AlgebraicTopology.Singular.singularToConstantInjectiveResolution
          (TopCat.of (ComplexPoint X)) hX) ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap
      (resolution (TopCat.of (ComplexPoint X))).ι ComplexShape.embeddingUpNat
  rw [← HomologicalComplex.extendMap_comp,
    AlgebraicTopology.Singular.constants_comp_singularToConstantInjectiveResolution]

end HodgeLean.Foundations.Program.Q2
