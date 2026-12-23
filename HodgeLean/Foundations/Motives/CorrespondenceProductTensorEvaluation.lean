module

public import HodgeLean.Foundations.Library.Singular.ProductCohomologyComparison
public import HodgeLean.Foundations.Library.Singular.RationalDualMapNormalization

@[expose] public section

/-! # Original evaluation through the actual singular product comparison
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original product-cohomology comparison retains evaluation on the actual
tensor homology class under the original tensor-to-product chain map.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, Eilenberg--Zilber and universal coefficients. -/
theorem productTensorCohomology_evaluation (X Y : TopCat.{0}) (n : ℕ)
    (β : ((rationalChains (TopCat.of (X × Y))).sc n).linearDual.homology)
    (v : (rationalTensorChains X Y).homology n) :
    ((rationalTensorChains X Y).sc n).linearDualHomologyEquiv
        (rationalProductTensorCohomologyEquiv X Y n β) v =
      ((rationalChains (TopCat.of (X × Y))).sc n).linearDualHomologyEquiv β
        ((HomologicalComplex.homologyMap (tensorProductComparison X Y) n).hom v) := by
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) n).map (tensorProductComparison X Y)
  have hm : (rationalProductTensorCohomologyEquiv X Y n).toLinearMap =
      (ShortComplex.homologyMap (ShortComplex.linearDualMap F)).hom :=
    rationalDualCohomologyHomotopyEquiv_map (rationalProductTensorHomotopyEquiv X Y) n
  change ((rationalTensorChains X Y).sc n).linearDualHomologyEquiv
    ((rationalProductTensorCohomologyEquiv X Y n).toLinearMap β) v = _
  rw [hm]
  exact congrArg (fun l => l v) (ShortComplex.linearDualHomologyEquiv_naturality F β)

end HodgeLean.Foundations.Motives
