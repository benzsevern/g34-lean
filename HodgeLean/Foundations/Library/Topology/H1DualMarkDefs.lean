module

public import HodgeLean.Foundations.Library.IntegralHomology.Basic
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedDefs
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-! # The dual-homology mark of rational singular `H¹` (Leray chain S, unit L1: definition)

`h1DualMark X : H¹(X; ℚ) ≃ₗ[ℚ] Hom_ℤ(H₁(X; ℤ), ℚ)`, the universal coefficient isomorphism over `ℚ`
(`cohomologyEquivDualHomology`) followed by the dual of rational coefficient extension
`coefficientH1 : H₁(X; ℤ) → H₁(X; ℚ)`, which is a base change by `coefficient_baseChange`.
The integral side is `b6m_H1 X`, the module the family continuations act on through
`b6m_H1Equiv`.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.Topology

/-- **The dual-homology mark of `H¹(X; ℚ)`.** A rational singular class `α` goes to the integral
functional `z ↦ ⟨α, z ⊗ 1⟩`: universal coefficients over the field `ℚ`, then the dual of the base
change `ℚ ⊗ H₁(X; ℤ) ≃ H₁(X; ℚ)`, then restriction of scalars along `H₁(X; ℤ) → ℚ ⊗ H₁(X; ℤ)`.
Source: Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §3.1, Theorem 3.2
(universal coefficients for cohomology) and §3.A, Corollary 3A.4 (universal coefficients for
homology), citation not checked against the text; `cohomologyEquivDualHomology`,
`IntegralHomology.coefficient_baseChange`, `LinearMap.liftBaseChangeEquiv`.

Program-layer copy: `G34Native.singularH1Characters` (`SingularCurveFactor.lean`) is this composite
followed by `G34Native.integralLinearCharacters`, with target `Homology ℤ X 1 →+ ℚ`. The two agree:
`integralLinearCharacters _ (h1DualMark X α) = singularH1Characters X α` is an `example` in
`CohomologyContinuationChecks.lean` (a Library file cannot import that Program file). -/
def h1DualMark (X : TopCat.{0}) :
    Cohomology ℚ X 1 ≃ₗ[ℚ] (HodgeLean.Foundations.Program.b6m_H1 X →ₗ[ℤ] ℚ) :=
  (cohomologyEquivDualHomology ℚ X 1).trans
    (((IntegralHomology.coefficient_baseChange X
        (IntegralHomology.coefficient_chainMap X).choose
        (IntegralHomology.coefficient_chainMap X).choose_spec).equiv).dualMap.trans
      (LinearMap.liftBaseChangeEquiv ℚ).symm)

example (X : TopCat.{0}) : h1DualMark X 0 = 0 := map_zero _

/-- **Evaluation of the mark.** `h1DualMark X α z` is the universal coefficient pairing of `α` with
the rational coefficient extension of the integral class `z` (coefficient one). Source: Hatcher,
*Algebraic Topology* (2002), §3.A, change of coefficients (citation not checked against the text);
`IsBaseChange.equiv_tmul`, `LinearMap.liftBaseChangeEquiv_symm_apply`. -/
theorem h1DualMark_apply (X : TopCat.{0}) (α : Cohomology ℚ X 1)
    (z : HodgeLean.Foundations.Program.b6m_H1 X) :
    h1DualMark X α z =
      cohomologyEquivDualHomology ℚ X 1 α
        (IntegralHomology.coefficientH1 X (IntegralHomology.coefficient_chainMap X).choose z) := by
  have hb := IntegralHomology.coefficient_baseChange X (IntegralHomology.coefficient_chainMap X).choose
    (IntegralHomology.coefficient_chainMap X).choose_spec
  change cohomologyEquivDualHomology ℚ X 1 α (hb.equiv ((1 : ℚ) ⊗ₜ[ℤ] z)) = _
  exact congrArg (cohomologyEquivDualHomology ℚ X 1 α) ((hb.equiv_tmul (1 : ℚ) z).trans (one_smul ℚ _))

example (X : TopCat.{0}) (z : HodgeLean.Foundations.Program.b6m_H1 X) : h1DualMark X 0 z = 0 := by
  rw [map_zero, LinearMap.zero_apply]

end HodgeLean.Foundations.Library.Topology
