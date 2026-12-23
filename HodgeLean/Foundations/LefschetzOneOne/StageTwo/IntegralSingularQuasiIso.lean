module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingularResolution

@[expose] public section

/-! Integral singular resolution quasi-isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The augmentation-preserving integral comparison is a quasi-isomorphism.
Source: Bredon, Sheaf Theory, second edition, II.4 and III.1. -/
instance toInjectiveResolution_quasiIso (X : TopCat.{0})
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) :
    QuasiIso (toInjectiveResolution X hX) := by
  let a := constantsToSingularCochainSheafComplex ℤ X
  letI : QuasiIso a :=
    constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hX
  haveI : QuasiIso (a ≫ toInjectiveResolution X hX) := by
    rw [show a = constantsToSingularCochainSheafComplex ℤ X from rfl,
      constants_comp_toInjectiveResolution]
    exact (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).quasiIso
  exact quasiIso_of_comp_left a _

#print axioms toInjectiveResolution_quasiIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
