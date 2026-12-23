module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneLogarithmicCochain
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalCoordinateUnit

@[expose] public section

noncomputable section
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- In complex normal dimension one, the fixed inverse real-coordinate homeomorphism is exactly real part plus imaginary part times `i`.
Source: HodgeConjecture complexRealHomeomorph and Complex.piBasisOneI. -/
theorem complexNormalCoordinate_inverse (v : Fin 2 → ℝ) :
    (complexRealHomeomorph 1).symm v 0 = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  change ((Complex.piBasisOneI 1).equivFun.symm v) 0 = _
  rw [Module.Basis.equivFun_symm_apply]
  simp [Complex.piBasisOneI, Module.Basis.reindex_apply, Module.Basis.smulTower'_apply,
    Fin.sum_univ_two, finProdFinEquiv, Fin.modNat, Fin.divNat, Pi.single_apply]

#print axioms complexNormalCoordinate_inverse
/-- The actual real normal coordinate pulls back through the fixed coordinate isomorphism to the literal complex normal coordinate.
Source: complexNormalCoordinate_inverse; HodgeConjecture standardComplexRealPairIso. -/
theorem complexNormalCoordinateUnit_real_transport (z : (puncturedPair ℂ 1).snd) :
    normalPlaneCoordinate (TopPair.Hom.snd (standardComplexRealPairIso 1).hom z) =
      complexNormalCoordinateUnit z := by
  apply Subtype.ext
  have h := complexNormalCoordinate_inverse ((complexRealHomeomorph 1) z.val)
  rw [Homeomorph.symm_apply_apply] at h
  exact h.symm

#print axioms complexNormalCoordinateUnit_real_transport
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
