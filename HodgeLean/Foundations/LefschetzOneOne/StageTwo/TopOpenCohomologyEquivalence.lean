module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TopOpenCohomologyCoefficients
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralTopOpenSheafComparison

@[expose] public section

/-! Bijectivity of the coefficient-compatible top-open comparisons. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

variable (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    [T2Space X] [∀ U : Opens X, ParacompactSpace U]

/-- The integral top-open comparison is bijective for locally contractible
Hausdorff spaces with paracompact opens. -/
theorem topOpenIntegralCohomologyMap_bijective (n : ℕ) :
    Function.Bijective (topOpenIntegralCohomologyMap X hX n) := by
  letI : ParacompactSpace X := (Homeomorph.Set.univ X).paracompactSpace_iff.mp
    (inferInstance : ParacompactSpace (⊤ : Opens X))
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  letI : QuasiIso ((Γ.mapHomologicalComplex (.up ℕ)).map (toInjectiveResolution X hX)) :=
    globalSections_toInjectiveResolution_quasiIso X hX
  letI : QuasiIso (integralGlobalResolutionComparison X hX) := by
    dsimp only [integralGlobalResolutionComparison]
    infer_instance
  let e := (asIso (HomologicalComplex.homologyMap
    (integralGlobalResolutionComparison X hX) n)).addCommGroupIsoToAddEquiv
  exact (resolutionCohomologyEquiv X n).bijective.comp
    (((globalSectionsRegradeIso X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).cocomplex n
      ).symm.addCommGroupIsoToAddEquiv).bijective.comp e.bijective)

/-- The rational top-open comparison is bijective with the same geometric scope. -/
theorem topOpenRationalCohomologyMap_bijective (n : ℕ) :
    Function.Bijective (topOpenRationalCohomologyMap X hX n) := by
  letI : ParacompactSpace X := (Homeomorph.Set.univ X).paracompactSpace_iff.mp
    (inferInstance : ParacompactSpace (⊤ : Opens X))
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  letI : QuasiIso (topOpenToGlobalSingularCochainSheafComplex ℚ X) :=
    topOpenToGlobalSingularCochainSheafComplex_quasiIso
  letI : QuasiIso ((Γ.mapHomologicalComplex (.up ℕ)).map
      (singularToConstantInjectiveResolution X hX)) := by
    apply TopCat.Sheaf.globalSectionsNat_map_quasiIso
    · intro n
      exact singularCochainSheaf_isFlasque_of_opens_paracompact (R := ℚ) (X := X) n
    · intro n
      exact @TopCat.Sheaf.injective_isFlasque _ _
        ((TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).injective n)
  letI : QuasiIso (rationalGlobalResolutionComparison X hX) := by
    dsimp only [rationalGlobalResolutionComparison]
    infer_instance
  let e := (asIso (HomologicalComplex.homologyMap
    (rationalGlobalResolutionComparison X hX) n)).addCommGroupIsoToAddEquiv
  exact (HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n).bijective.comp
    (((globalSectionsRegradeIso X
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).cocomplex n
      ).symm.addCommGroupIsoToAddEquiv).bijective.comp e.bijective)

#print axioms topOpenIntegralCohomologyMap_bijective
#print axioms topOpenRationalCohomologyMap_bijective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
