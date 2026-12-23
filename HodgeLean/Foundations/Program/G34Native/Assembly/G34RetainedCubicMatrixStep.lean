module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMatrixStepProofs

/-! # A5 — sections of the evaluated degree matrix

Implication from the normalized degree projection to its effect on the
free homogeneous coordinates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
namespace G34RetainedCubicMatrixStep

/-- The matrix in the shared degree basis acts by the normalized projection on homogeneous forms.
Source: Mathlib v4.36.0, Lemma `RingHom.map_mulVec`. -/
theorem retainedDegreeQuotientMatrix_mulVec
    {N d k s : ℕ} (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d)
    (B : Fin s → Fin k → ℂ) (a : homogeneousSubmodule (Fin (N + 1)) ℂ d) :
    let ρ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    (retainedDegreeQuotientMatrix order B).mulVec (fun j => ρ (degreeCoordinates N d a j)) =
      fun l => ρ (retainedDegreeProjection order B a l) :=
  retainedDegreeQuotientMatrix_mulVec_aux order B a

example {N d k s : ℕ} (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d)
    (B : Fin s → Fin k → ℂ) (a : homogeneousSubmodule (Fin (N + 1)) ℂ d) (l : Fin k) :
    let ρ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    (retainedDegreeQuotientMatrix order B).mulVec (fun j => ρ (degreeCoordinates N d a j)) l =
      ρ (retainedDegreeProjection order B a l) :=
  congrFun (retainedDegreeQuotientMatrix_mulVec order B a) l

#print axioms retainedDegreeQuotientMatrix_mulVec

end G34RetainedCubicMatrixStep
end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
