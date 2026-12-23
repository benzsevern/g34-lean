module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralPlusComparison

@[expose] public section

/-! Top-open integral singular cochains compute global sheaf cohomology. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The literal integral top-open-to-global-sheaf map is a quasi-isomorphism on a paracompact Hausdorff space.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
instance topOpenSheafComparison_quasiIso (X : TopCat.{0})
    [ParacompactSpace X] [T2Space X] :
    QuasiIso (topOpenToGlobalSingularCochainSheafComplex ℤ X) := by
  dsimp only [topOpenToGlobalSingularCochainSheafComplex,
    topOpenToGlobalSingularCochainPlusPlusComplex]
  infer_instance

#print axioms topOpenSheafComparison_quasiIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
