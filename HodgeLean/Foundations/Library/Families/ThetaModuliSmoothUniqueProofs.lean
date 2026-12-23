module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
public import HodgeLean.Foundations.Library.Families.SatisfyingFineModuliUnique

/-! # G34 HMOD.4, S1-F: body of the uniqueness of fine moduli over `ℂ`

The body of `satisfying_isFineModuli_unique` (`ThetaModuliSmoothUnique.lean`): the amended target
`satisfying_isFineModuli_unique_target` (with the hypothesis that `Q` is stable under
`PolarisedAbelianScheme.IsPullback`) is `PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso` at base `B := ℂ`,
applied as `fineModuli_iso_at_A1` applies it.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- Body of `satisfying_isFineModuli_unique`: the base-`ℂ` case of
`PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso`. Source: Mumford, *Geometric Invariant
Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not checked against the text), as cited by
`PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso`. -/
theorem satisfying_isFineModuli_unique_aux : satisfying_isFineModuli_unique_target := by
  intro g d n Q hQ M M₀ πM πM₀ pt pt₀ hM hM₀
  exact PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso hQ hM hM₀

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
