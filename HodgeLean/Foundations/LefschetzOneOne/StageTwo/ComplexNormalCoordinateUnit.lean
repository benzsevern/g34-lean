module

public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.NormalProjectionCoclass

@[expose] public section

/-! # Literal complex normal coordinate -/

noncomputable section

open CategoryTheory AlgebraicTopology.Singular TopologicalSpace

namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The literal nonzero complex normal coordinate on the punctured one-dimensional complex normal space.
Source: HodgeConjecture puncturedPair and standardComplexRealPairIso. -/
def complexNormalCoordinateUnit : C((puncturedPair ℂ 1).snd, {z : ℂ // z ≠ 0}) where
  toFun z := ⟨z.val 0, by
    intro h
    apply z.property
    change z.val = 0
    ext j
    fin_cases j
    exact h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply 0).comp continuous_subtype_val

example (z : (puncturedPair ℂ 1).snd) :
    (complexNormalCoordinateUnit z).val = z.val 0 := rfl

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
