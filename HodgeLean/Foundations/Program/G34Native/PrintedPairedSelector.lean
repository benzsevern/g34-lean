module

public import HodgeLean.Foundations.Program.G34Native.PairedCharacterAction
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticGenerator
public import HodgeLean.Foundations.Program.G34Native.PrintedRankOneReflection
public import HodgeLean.Foundations.Program.G34Native.PrintedRationalCharacter

@[expose] public section

/-! # Separation and normalization of the printed conjugate character pair -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

local instance printedIrreducible : printedRepresentation.IsIrreducible :=
  printedRepresentation_irreducible

/-- The retained central word acts by the original cube root on the printed representation.
Source: G34 Appendix A; `printedQuadraticScalar_matrix`. -/
theorem printedRepresentation_scalar :
    printedRepresentation printedQuadraticScalar = skelg34_omega • LinearMap.id := by
  apply LinearMap.ext
  intro v
  change (printedMatrix printedQuadraticScalar).mulVec v = skelg34_omega • v
  rw [printedQuadraticScalar_matrix, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The same central word acts by the conjugate root on the retained conjugate space.
Source: Serre, §6; G34 Appendix A. -/
theorem printedBarRepresentation_scalar :
    HurwitzPrymRex_barRep printedRepresentation printedQuadraticScalar =
      star skelg34_omega • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply HurwitzPrymRex_Bar.ext
  change printedRepresentation printedQuadraticScalar v.val =
    star (star skelg34_omega) • v.val
  rw [star_star, printedRepresentation_scalar]
  rfl

/-- The two scalar characters are distinct.
Source: G34 Appendix A; the specified root has nonzero imaginary part. -/
theorem printedOmega_ne_conjugate : skelg34_omega ≠ star skelg34_omega := by
  intro h
  have hi := congrArg Complex.im h
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  norm_num [skelg34_omega, Complex.mul_im, Complex.div_im] at hi
  linarith

/-- The conjugate reflection representation has no nonzero map to the original one.
Source: Serre, §§2.2, 2.6; their different central scalar characters. -/
theorem printedBar_intertwiner_zero
    (f : Representation.IntertwiningMap (HurwitzPrymRex_barRep printedRepresentation)
      printedRepresentation) : f = 0 :=
  intertwiner_zero_of_scalar _ _ printedQuadraticScalar _ _
    printedOmega_ne_conjugate.symm printedBarRepresentation_scalar printedRepresentation_scalar f

/-- The paired central selector on the printed representation has normalization by six.
Source: Serre, §§2.6, 6; `pairedCharacterAction_self`. -/
theorem printedPairedSelector_normalization :
    (6 : ℂ) • pairedCharacterAction printedRepresentation printedRepresentation =
      (Fintype.card PrintedReflectionGroup : ℂ) • LinearMap.id := by
  simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.cast_ofNat]
    using pairedCharacterAction_self printedRepresentation printedBar_intertwiner_zero

#print axioms printedRepresentation_scalar
#print axioms printedBarRepresentation_scalar
#print axioms printedOmega_ne_conjugate
#print axioms printedBar_intertwiner_zero
#print axioms printedPairedSelector_normalization
end HodgeLean.Foundations.Program.G34Native
