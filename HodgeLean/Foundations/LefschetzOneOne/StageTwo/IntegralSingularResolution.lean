module

public import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularFlasqueModel

@[expose] public section

/-! Integral singular cochains and the fixed constant-sheaf resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

variable (X : TopCat.{0})
variable (hX : ∀ (x : X) (U : Opens X), x ∈ U →
  ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)

/-- The integral singular resolution maps to the fixed injective resolution.
Source: Bredon, Sheaf Theory, second edition, II.4 and III.1. -/
def toInjectiveResolution :
    singularCochainSheafComplex ℤ X ⟶
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).cocomplex :=
  letI : Mono (constantsToSingularCochainSheafComplex ℤ X) :=
    constantsToSingularCochainSheafComplex_mono ℤ X
  letI : QuasiIso (constantsToSingularCochainSheafComplex ℤ X) :=
    constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hX
  CochainComplex.liftToInjectiveNat (constantsToSingularCochainSheafComplex ℤ X)
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).ι
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).injective

/-- The comparison retains the literal integral constant augmentation.
Source: Bredon, Sheaf Theory, second edition, II.4 and III.1. -/
@[reassoc]
theorem constants_comp_toInjectiveResolution :
    constantsToSingularCochainSheafComplex ℤ X ≫ toInjectiveResolution X hX =
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).ι := by
  letI : Mono (constantsToSingularCochainSheafComplex ℤ X) :=
    constantsToSingularCochainSheafComplex_mono ℤ X
  letI : QuasiIso (constantsToSingularCochainSheafComplex ℤ X) :=
    constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hX
  exact CochainComplex.comp_liftToInjectiveNat _ _
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).injective

#print axioms constants_comp_toInjectiveResolution
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
