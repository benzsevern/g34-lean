module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralGlobalComparison

@[expose] public section

/-! Differentials of raw global integral cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Raw global sections retain the literal top-open integral cochain differential.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem rawDifferential_apply (X : TopCat.{0}) (i j : ℕ)
    (φ : OpenCochains ℤ X (op ⊤) i) :
    (globalRawSingularCochainComplex ℤ X).d i j φ =
      (topOpenForgottenSingularCochainComplex ℤ X).d i j φ := by
  have h := ConcreteCategory.congr_hom
    ((globalRawSingularCochainComplexIso ℤ X).hom.comm i j) φ
  simpa only [ConcreteCategory.comp_apply,
    globalRawSingularCochainComplexIso_hom_f_apply] using h.symm

#print axioms rawDifferential_apply
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
