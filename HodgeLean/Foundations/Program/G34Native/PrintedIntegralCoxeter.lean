module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitArithmetic

@[expose] public section

/-! # An integral word certificate for the quadratic scalar action -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Three times each reflection, before evaluating the Eisenstein coordinates.
Source: G34 v1.5, Appendix A, reflection formula and root norms 2 and 6. -/
def printedReflectionNumerator (i : Fin 10) : Matrix (Fin 6) (Fin 6) ReflectionInteger :=
  (3 : ReflectionInteger) • 1 -
    (![1, 3, 3, 1, 1, 1, 3, 1, 3, 3] i : ReflectionInteger) •
      Matrix.vecMulVec (reflectionIntegerRoot i)
        (fun k ↦ reflectionIntegerConjugate (reflectionIntegerRoot i k))

/-- A specified six-generator word, with its denominator retained.
Source: the ten matrices in G34 v1.5, Appendix A. -/
def printedIntegralCoxeter : Matrix (Fin 6) (Fin 6) ReflectionInteger :=
  printedReflectionNumerator 0 * printedReflectionNumerator 1 *
    printedReflectionNumerator 2 * printedReflectionNumerator 6 *
      printedReflectionNumerator 8 * printedReflectionNumerator 9

/-- Exact integer certificate: the fifth power of the six-letter word is the scalar -ω,
with the denominator 3 raised to the thirtieth power.
Source: direct multiplication of the G34 v1.5, Appendix A matrices. -/
theorem printedIntegralCoxeter_fifth : printedIntegralCoxeter ^ 5 =
    (3 ^ 30 : ReflectionInteger) • Matrix.scalar (Fin 6) (⟨0, -1⟩ : ReflectionInteger) := by
  decide +kernel

#print axioms printedIntegralCoxeter_fifth
end HodgeLean.Foundations.Program.G34Native
