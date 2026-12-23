module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.GlobalResolutionCoefficients
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ResolutionCohomologyCoefficients
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.GlobalSectionsRegrading

@[expose] public section

/-! Literal coefficient compatibility from top-open singular cochains to sheaf cohomology. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The actual integral top-open cohomology comparison. -/
def topOpenIntegralCohomologyMap (X : TopCat.{0})
    (hX : ∀ (x : X) (U : TopologicalSpace.Opens X), x ∈ U →
      ∃ V : TopologicalSpace.Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) (n : ℕ) :
    (globalRawSingularCochainComplex ℤ X).homology n →+
      Sheaf.H ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of ℤ)) n :=
  (resolutionCohomologyEquiv X n).toAddMonoidHom.comp
    ((globalSectionsRegradeIso X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).cocomplex n
      ).inv.hom.comp (HomologicalComplex.homologyMap (integralGlobalResolutionComparison X hX) n).hom)

/-- The actual rational top-open cohomology comparison. -/
def topOpenRationalCohomologyMap (X : TopCat.{0})
    (hX : ∀ (x : X) (U : TopologicalSpace.Opens X), x ∈ U →
      ∃ V : TopologicalSpace.Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) (n : ℕ) :
    (globalRawSingularCochainComplex ℚ X).homology n →+
      Sheaf.H ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of ℚ)) n :=
  (HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n).toAddMonoidHom.comp
    ((globalSectionsRegradeIso X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).cocomplex n
      ).inv.hom.comp (HomologicalComplex.homologyMap (rationalGlobalResolutionComparison X hX) n).hom)

/-- The top-open comparison carries the literal integer-to-rational coefficient
map to the fixed constant-sheaf cohomology map. -/
theorem topOpenCohomologyMap_coefficients (X : TopCat.{0})
    (hX : ∀ (x : X) (U : TopologicalSpace.Opens X), x ∈ U →
      ∃ V : TopologicalSpace.Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (v : (globalRawSingularCochainComplex ℤ X).homology n) :
    topOpenRationalCohomologyMap X hX n
      (HomologicalComplex.homologyMap (globalRawCoefficients (Int.castAddHom ℚ) X) n v) =
    Sheaf.H.map
      ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) n
      (topOpenIntegralCohomologyMap X hX n v) := by
  let R := TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)
  let S := TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  let b := HomologicalComplex.homologyMap
    ((Γ.mapHomologicalComplex (.up ℕ)).map (rationalResolutionMap X)) n
  let d := HomologicalComplex.homologyMap (globalResolutionCoefficientMap X) (n : ℤ)
  have hn : d ≫ (globalSectionsRegradeIso X S.cocomplex n).hom =
      (globalSectionsRegradeIso X R.cocomplex n).hom ≫ b :=
    globalSectionsRegradeIso_naturality X (rationalResolutionMap X) n
  have hi : b ≫ (globalSectionsRegradeIso X S.cocomplex n).inv =
      (globalSectionsRegradeIso X R.cocomplex n).inv ≫ d := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hg := ConcreteCategory.congr_hom (globalResolutionCoefficientHomology X hX n) v
  simp only [ConcreteCategory.comp_apply] at hg
  change HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n
    ((globalSectionsRegradeIso X S.cocomplex n).inv
      (HomologicalComplex.homologyMap (rationalGlobalResolutionComparison X hX) n
        (HomologicalComplex.homologyMap (globalRawCoefficients (Int.castAddHom ℚ) X) n v))) = _
  rw [← hg]
  have he := ConcreteCategory.congr_hom hi
    (HomologicalComplex.homologyMap (integralGlobalResolutionComparison X hX) n v)
  simp only [ConcreteCategory.comp_apply] at he
  rw [he]
  exact resolutionCohomologyEquiv_coefficients X n
    ((globalSectionsRegradeIso X R.cocomplex n).inv
      (HomologicalComplex.homologyMap (integralGlobalResolutionComparison X hX) n v))

#print axioms topOpenCohomologyMap_coefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
