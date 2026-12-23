module

public import HodgeLean.Foundations.Program.SchoenTransferQ2SourceNormalization
public import HodgeLean.Foundations.Program.SchoenTransferQ2RegradeNormalization

@[expose] public section

/-! The actual singular section class in the two rational comparison constructions. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace Opposite AlgebraicTopology.Singular
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Program.Q2

variable (X : Over (Spec ↧ℂ))

/-- The raw singular class mapped to the integer-indexed global cochain sections. -/
def singularSectionClass (n : ℕ) (v : Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (singularCochainSheafComplexInt X ℚ)).homology (n : ℤ) :=
  (HomologicalComplex.homologyMapIso
      (HodgeLean.Foundations.globalSectionsSingularCochainComplexIntIsoExtendField ℚ X) (n : ℤ)).inv
    (((globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl).inv
      (HomologicalComplex.homologyMap
        (topOpenToGlobalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))) n
        (ordinarySingularCohomologyEquivGlobalRaw ℚ (TopCat.of (ComplexPoint X)) n v)))

/-- The legacy comparison uses this literal global section class and the edge map. -/
theorem singularToFieldCohomology_edge [IsIntegral X.left] [Smooth X.hom]
    (n : ℕ) (v : Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    HodgeLean.Foundations.singularToFieldCohomology ℚ X n v =
      hypercohomologyAddEquivConstantCohomology ℚ X n
        ((HodgeLean.Foundations.fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)).symm
          (HodgeLean.Foundations.globalSectionsToHypercohomology X
            (singularCochainSheafComplexInt X ℚ) (n : ℤ) (singularSectionClass X n v))) := by
  rfl

/-- The raw section class uses the same inverse canonical regrading. -/
theorem singularSectionClass_regrade (n : ℕ)
    (v : Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    singularSectionClass X n v =
      (globalSectionsRegradeIso (TopCat.of (ComplexPoint X))
        (singularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))) n).inv
        (HomologicalComplex.homologyMap
          (topOpenToGlobalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))) n
          (ordinarySingularCohomologyEquivGlobalRaw ℚ (TopCat.of (ComplexPoint X)) n v)) := by
  have hi : HodgeLean.Foundations.globalSectionsSingularCochainComplexIntIsoExtendField ℚ X =
      HomologicalComplex.mapExtendCanonicalIso
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
          (TopCat.of (ComplexPoint X)))
        (singularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X)))
        ComplexShape.embeddingUpNat := by
    apply Iso.ext
    exact singularGlobalSectionsIso_hom X
  unfold singularSectionClass globalSectionsRegradeIso
  erw [hi]
  all_goals rfl

/-- The M1 comparison is the chosen-resolution map of the literal singular section class. -/
theorem comparison_resolution_sections
    (hX : ∀ (x : ComplexPoint X) (U : Opens (ComplexPoint X)), x ∈ U →
      ∃ V : Opens (ComplexPoint X), x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (v : Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    comparison (TopCat.of (ComplexPoint X)) hX n v =
      resolutionCohomologyEquiv (TopCat.of (ComplexPoint X)) n
        (HomologicalComplex.homologyMap
          (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
            (TopCat.of (ComplexPoint X))).mapHomologicalComplex (.up ℤ)).map
            (HomologicalComplex.extendMap
              (singularToConstantInjectiveResolution (TopCat.of (ComplexPoint X)) hX)
              ComplexShape.embeddingUpNat)) (n : ℤ) (singularSectionClass X n v)) := by
  erw [singularSectionClass_regrade X n v]
  exact comparison_regrade_sections (TopCat.of (ComplexPoint X)) hX n v

/-- The two source comparisons agree on their actual normalized coefficient maps. -/
theorem comparison_eq_singularToFieldCohomology [IsIntegral X.left] [Smooth X.hom]
    (hX : ∀ (x : ComplexPoint X) (U : Opens (ComplexPoint X)), x ∈ U →
      ∃ V : Opens (ComplexPoint X), x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (v : Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    comparison (TopCat.of (ComplexPoint X)) hX n v =
      HodgeLean.Foundations.singularToFieldCohomology ℚ X n v := by
  apply (hypercohomologyAddEquivConstantCohomology ℚ X n).symm.injective
  apply (Localization.SmallShiftedHom.postcompEquiv.{1}
    (W := analyticQuasiIsomorphisms X) (X := constantIntegerSheafComplexInt X)
    (ambientRationalInjectiveAugmentation X)
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (a := (n : ℤ))).injective
  change hypercohomologyMap X (ambientRationalInjectiveAugmentation X) n
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (comparison (TopCat.of (ComplexPoint X)) hX n v)) =
    hypercohomologyMap X (ambientRationalInjectiveAugmentation X) n
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (HodgeLean.Foundations.singularToFieldCohomology ℚ X n v))
  rw [comparison_resolution_sections X hX n v, singularToFieldCohomology_edge,
    AddEquiv.symm_apply_apply]
  let u := singularSectionClass X n v
  let f : singularCochainSheafComplexInt X ℚ ⟶ ambientRationalInjectiveComplex X :=
    singularToConstantInjectiveComplex (TopCat.of (ComplexPoint X)) hX
  let y : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (resolution (TopCat.of (ComplexPoint X))).cochainComplex).homology (n : ℤ) :=
    HomologicalComplex.homologyMap
      (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
        (TopCat.of (ComplexPoint X))).mapHomologicalComplex (.up ℤ)).map f) (n : ℤ) u
  change hypercohomologyMap X (ambientRationalInjectiveAugmentation X) n
      ((hypercohomologyAddEquivConstantCohomology ℚ X n).symm
        (resolutionCohomologyEquiv (TopCat.of (ComplexPoint X)) n y)) =
    hypercohomologyMap X (ambientRationalInjectiveAugmentation X) n
      ((HodgeLean.Foundations.fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)).symm
        (HodgeLean.Foundations.globalSectionsToHypercohomology X
          (singularCochainSheafComplexInt X ℚ) n u))
  calc
    _ = HodgeLean.Foundations.globalSectionsToHypercohomology X
        (resolution (TopCat.of (ComplexPoint X))).cochainComplex n y :=
      resolutionCohomologyEquiv_edge X n y
    _ = hypercohomologyMap X f n
        (HodgeLean.Foundations.globalSectionsToHypercohomology X
          (singularCochainSheafComplexInt X ℚ) n u) :=
      HodgeLean.Foundations.globalSectionsToHypercohomology_naturality X f n u
    _ = hypercohomologyMap X f n
        (hypercohomologyMap X (constantsToSingularCochainComplexInt X ℚ) n
          ((HodgeLean.Foundations.fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)).symm
            (HodgeLean.Foundations.globalSectionsToHypercohomology X
              (singularCochainSheafComplexInt X ℚ) n u))) := by
      apply congrArg (hypercohomologyMap X f n)
      exact (AddEquiv.apply_symm_apply
        (HodgeLean.Foundations.fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)) _).symm
    _ = _ := by
      rw [← hypercohomologyMap_comp_apply, singularInjective_augmentation X hX]
      rfl

end HodgeLean.Foundations.Program.Q2
