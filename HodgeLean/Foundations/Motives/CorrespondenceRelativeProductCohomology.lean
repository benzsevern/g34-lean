module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductEquivalence
public import HodgeLean.Foundations.Library.Singular.RationalDualMapNormalization

@[expose] public section

/-! # Original relative cohomology through the actual relative product comparison
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original relative product cohomology is transported to actual dual
cohomology of the original relative tensor quotient by the original cross map.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative Eilenberg--Zilber. -/
def rightRelativeProductTensorCohomologyEquiv (X : TopCat.{0}) (P : TopPair.{0}) (n : ℕ) :
    RelativeCohomology ℚ (rightProductPair X P) n ≃ₗ[ℚ]
      ((rightRelativeTensorChains X P).sc n).linearDual.homology :=
  (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)) n)).toLinearEquiv.trans
    (rationalDualCohomologyHomotopyEquiv (rightRelativeProductTensorHomotopyEquiv X P) n)

/-- Original relative product cohomology evaluates on the original tensor
homology class through the actual original cross-chain comparison.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, naturality of universal coefficients. -/
theorem rightRelativeProductTensorCohomology_evaluation
    (X : TopCat.{0}) (P : TopPair.{0}) (n : ℕ)
    (β : RelativeCohomology ℚ (rightProductPair X P) n)
    (v : (rightRelativeTensorChains X P).homology n) :
    ((rightRelativeTensorChains X P).sc n).linearDualHomologyEquiv
        (rightRelativeProductTensorCohomologyEquiv X P n β) v =
      relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) n β
        ((HomologicalComplex.homologyMap (rightRelativeProductComparison X P) n).hom v) := by
  let e := rightRelativeProductTensorHomotopyEquiv X P
  let E := (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)) n)).toLinearEquiv
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) n).map (rightRelativeProductComparison X P)
  change ((rightRelativeTensorChains X P).sc n).linearDualHomologyEquiv
    ((rationalDualCohomologyHomotopyEquiv e n).toLinearMap (E β)) v = _
  rw [rationalDualCohomologyHomotopyEquiv_map]
  exact congrArg (fun l => l v) (ShortComplex.linearDualHomologyEquiv_naturality F (E β))

end HodgeLean.Foundations.Motives
