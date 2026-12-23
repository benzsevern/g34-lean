module

public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveProjector
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicUnitary

@[expose] public section

/-! # Self-adjointness of the retained primitive projector -/
set_option maxHeartbeats 200000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native

/-- Inversion in the printed group is the matrix adjoint.
Source: G34 v1.5, Appendix A; the unitary reflection representation. -/
theorem printedMatrix_inverse_adjoint (g : PrintedReflectionGroup) :
    printedMatrix g⁻¹ = (printedMatrix g)ᴴ := by
  have h := printedMatrix_unitary g
  calc
    printedMatrix g⁻¹ = 1 * printedMatrix g⁻¹ := (one_mul _).symm
    _ = ((printedMatrix g)ᴴ * printedMatrix g) * printedMatrix g⁻¹ := by rw [h]
    _ = (printedMatrix g)ᴴ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- The integral paired character numerator is invariant under inversion.
Source: Serre, Linear Representations of Finite Groups, §6; unitary characters. -/
theorem printedCentralCoefficient_inverse (g : PrintedReflectionGroup) :
    printedCentralCoefficient g⁻¹ = printedCentralCoefficient g := by
  apply Int.cast_injective (α := ℂ)
  rw [printedCentralCoefficient_cast, printedCentralCoefficient_cast]
  have ht (k : PrintedReflectionGroup) :
      LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation k⁻¹) =
        star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation k)) := by
    change LinearMap.trace ℂ _ (Matrix.toLin' (printedMatrix k⁻¹)) =
      star (LinearMap.trace ℂ _ (Matrix.toLin' (printedMatrix k)))
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq,
      printedMatrix_inverse_adjoint, Matrix.trace_conjTranspose]
  rw [inv_inv, ht, star_star, add_comm]

/-- The primitive reflection numerator is fixed by the group-ring involution.
Source: Serre, Linear Representations of Finite Groups, §6; centrality and s₀² = 1. -/
theorem printedPrimitiveCoefficient_inverse (g : PrintedReflectionGroup) :
    printedPrimitiveCoefficient g⁻¹ = printedPrimitiveCoefficient g := by
  simp only [printedPrimitiveCoefficient_difference, printedCentralCoefficient_inverse]
  congr 1
  have hs : (printedGenerator 0)⁻¹ = printedGenerator 0 :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_two, printedGenerator_sq])
  calc
    printedCentralCoefficient (g⁻¹ * printedGenerator 0) =
        printedCentralCoefficient ((g⁻¹ * printedGenerator 0)⁻¹) :=
      (printedCentralCoefficient_inverse _).symm
    _ = printedCentralCoefficient (printedGenerator 0 * g) := by rw [_root_.mul_inv_rev, hs, inv_inv]
    _ = printedCentralCoefficient (g * printedGenerator 0) := printedCentralCoefficient_cyclic _ _

/-- The retained numerator is self-adjoint on the original curve periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.1, 12.1; group-ring adjoints. -/
theorem printedPrimitiveCoefficient_selfAdjoint {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C))
    (hQ : b3_IsIntersectionForm ℂ Q) (x y : b3_periodLattice ℂ D.C) :
    Q (b4_groupEnd ℂ printedPrimitiveCoefficient x) y =
      Q x (b4_groupEnd ℂ printedPrimitiveCoefficient y) := by
  rw [b4_groupEnd_adjoint (Module.finrank_self ℂ) D.holomorphic_action Q hQ]
  simp only [printedPrimitiveCoefficient_inverse]

end HodgeLean.Foundations.Program.G34Native
