module

public import HodgeLean.Foundations.Program.G34Native.PrintedCubicSupport
public import HodgeLean.Foundations.Program.G34Native.CurveFactorData

@[expose] public section

/-! # Primitive factors of the same marked printed-group covers -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

local instance printedFactorPeriodsFinite {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) :
    Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance printedFactorPeriodsFree {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) :
    Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- The fixed integral quadratic generator has square -3 on the saturated primitive image
of the same cover's periods.
Source: G34 Lemma 3.3; Serre, §6; Birkenhake–Lange, §§5.3, 12.1. -/
theorem printedPrimitive_quadratic_sq {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r)
    (x : projectorLattice (b4_groupEnd ℂ (C := D.C) printedPrimitiveCoefficient)
      printedPrimitiveDenominator) :
    b4_groupEnd ℂ printedQuadraticCoefficient (b4_groupEnd ℂ printedQuadraticCoefficient x) =
      (-3 : ℤ) • (x : b3_periodLattice ℂ D.C) := by
  apply printedQuadraticCoefficient_sq_on_projector D printedPrimitiveCoefficient
    printedPrimitiveDenominator printedPrimitiveDenominator_ne_zero _ x
  intro u
  have he := congrArg (fun f : AddMonoid.End (b3_periodLattice ℂ D.C) ↦ f u)
    (printedPrimitiveCoefficient_cubic_action (curvePeriodAction D))
  convert he using 1 <;> rfl

/-- The primitive rational factor data constructed from a marked cover of the actual printed
group. The coefficients and denominator are fixed independently of that cover. Its
intersection form is the original curve's intersection form.
Source: Serre, §§2.6, 6; Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1–12.2;
G34 Lemmas 3.3 and 9.1, Appendix A. -/
def printedCurveFactor {r : ℕ} (D : GaloisCurveCover PrintedReflectionGroup r) :
    CurveFactorData D := by
  let h := b3_exists_intersectionForm (E := ℂ) (C := D.C) (by simp)
  let Q := h.choose
  have hQ := h.choose_spec
  exact {
    degree := 6
    representation := printedRepresentation
    irreducible := printedRepresentation_irreducible
    coefficient := printedPrimitiveCoefficient
    coefficient_rank := printedPrimitiveCoefficient_rank
    kills_other := printedPrimitiveCoefficient_kills_other
    denominator := printedPrimitiveDenominator
    denominator_ne_zero := printedPrimitiveDenominator_ne_zero
    projector_sq := printedPrimitiveCoefficient_period_square D
    intersection := Q
    intersection_spec := hQ
    quadratic_coefficient := printedQuadraticCoefficient
    commutes := printedQuadraticCoefficient_commutes D printedPrimitiveCoefficient
    quadratic_sq := printedPrimitive_quadratic_sq D
    quadratic_skew := fun x y ↦ printedQuadraticCoefficient_skew D Q hQ x y }

#print axioms printedPrimitive_quadratic_sq
#print axioms printedCurveFactor
end HodgeLean.Foundations.Program.G34Native
