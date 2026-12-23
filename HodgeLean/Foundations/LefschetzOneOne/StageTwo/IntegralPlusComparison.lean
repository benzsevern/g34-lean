module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralPlusKernel

@[expose] public section

/-! Integral ordinary-to-first-plus cohomology comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The literal map from top-open integral cochains to global first-plus cochains is a quasi-isomorphism.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
instance topOpenPlusComparison_quasiIso (X : TopCat.{0}) :
    QuasiIso (topOpenToGlobalSingularCochainPlusComplex ℤ X) :=
  HomologicalComplex.quasiIso_of_epi_of_kernel_acyclic
    (topOpenToGlobalSingularCochainPlusComplex ℤ X) (topOpenPlusKernel_acyclic X)

#print axioms topOpenPlusComparison_quasiIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
