module

public import HodgeLean.Foundations.Program.G34Native.SingularCurveFactor

@[expose] public section

/-! # Normalization and naturality of integral singular characters -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Evaluation of the integral character is evaluation of the rational cohomology class on
coefficient extension of that exact integral class, with coefficient one.
Source: Hatcher, Algebraic Topology, §3.A, naturality of the universal coefficient comparison. -/
theorem singularH1Characters_coefficient (X : TopCat.{0})
    (α : Cohomology ℚ X 1) (z : Homology ℤ X 1) :
    singularH1Characters X α z =
      cohomologyEquivDualHomology ℚ X 1 α
        (IntegralHomology.coefficientH1 X (IntegralHomology.coefficient_chainMap X).choose z) := by
  let c := (IntegralHomology.coefficient_chainMap X).choose
  have hc := (IntegralHomology.coefficient_chainMap X).choose_spec
  change cohomologyEquivDualHomology ℚ X 1 α
      ((IntegralHomology.coefficient_baseChange X c hc).equiv ((1 : ℚ) ⊗ₜ[ℤ] z)) = _
  rw [IsBaseChange.equiv_tmul, one_smul]

/-- The normalized character comparison commutes with every continuous map, as a pullback
on characters and singular cohomology. No arbitrary marking or scalar enters this equation.
Source: Hatcher, Algebraic Topology, §3.A; naturality of coefficient extension and evaluation. -/
theorem singularH1Characters_natural {X Y : TopCat.{0}} (f : X ⟶ Y)
    (α : Cohomology ℚ Y 1) (z : Homology ℤ X 1) :
    singularH1Characters X (cohomologyMap ℚ 1 f α) z =
      singularH1Characters Y α (homologyMap ℤ 1 f z) := by
  rw [singularH1Characters_coefficient, cohomologyEquivDualHomology_cohomologyMap,
    singularH1Characters_coefficient]
  congr 1
  exact (IntegralHomology.coefficient_natural f
    (IntegralHomology.coefficient_chainMap X).choose (IntegralHomology.coefficient_chainMap Y).choose
    (IntegralHomology.coefficient_chainMap X).choose_spec
    (IntegralHomology.coefficient_chainMap Y).choose_spec z).symm

#print axioms singularH1Characters_coefficient
#print axioms singularH1Characters_natural
end HodgeLean.Foundations.Program.G34Native
