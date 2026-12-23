module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingularQuasiIso

@[expose] public section

/-! Global sections of the integral singular resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Global sections preserve the integral singular-to-injective comparison.
Source: Bredon, Sheaf Theory, second edition, II.4 and II.6. -/
theorem globalSections_toInjectiveResolution_quasiIso (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    [T2Space X] [∀ U : Opens X, ParacompactSpace U] :
    QuasiIso (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
      ).mapHomologicalComplex (.up ℕ)).map (toInjectiveResolution X hX)) := by
  apply TopCat.Sheaf.globalSectionsNat_map_quasiIso
  · intro n
    exact singularCochainSheaf_isFlasque_of_opens_paracompact (R := ℤ) (X := X) n
  · intro n
    exact @TopCat.Sheaf.injective_isFlasque _ _
      ((TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).injective n)

#print axioms globalSections_toInjectiveResolution_quasiIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
