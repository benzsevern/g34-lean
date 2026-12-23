module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicBasis

public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticSupport

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- A printed Appendix A class with its basis construction hidden from reduction.
Source: G34 v1.5, Appendix A (checked against source). -/
@[irreducible] def printedFibreBasisRepresentative (i : Fin 4 ⊕ Fin 4) :=
  printedParabolicBasis i

@[simp] theorem printedFibreBasisRepresentative_eq_cocycle (i : Fin 4 ⊕ Fin 4) :
    printedFibreBasisRepresentative i = printedParabolicCocycle i := by
  rw [printedFibreBasisRepresentative, printedParabolicBasis_apply]

@[simp] theorem printedParabolicBasis_repr_cocycle (i : Fin 4 ⊕ Fin 4) :
    printedParabolicBasis.repr (printedParabolicCocycle i) = Finsupp.single i 1 := by
  rw [← printedParabolicBasis_apply, Module.Basis.repr_self]

/-- Apply the printed quadratic numerator to a representative of the period lattice.
Source: G34 v1.5, §3.2, Lemma 3.3 and Appendix A (checked against source). -/
@[simp] theorem printedQuadraticCoefficient_apply {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) (x : b3_periodLattice ℂ D.C) :
    b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient x =
      curvePeriodAction D printedQuadraticScalar x -
        curvePeriodAction D printedQuadraticScalar⁻¹ x :=
  congrArg (fun f : AddMonoid.End (b3_periodLattice ℂ D.C) ↦ f x)
    (printedQuadraticCoefficient_end D)

#print axioms printedQuadraticCoefficient_apply
#print axioms printedFibreBasisRepresentative_eq_cocycle
#print axioms printedParabolicBasis_repr_cocycle

end HodgeLean.Foundations.Program.G34Native
