module

public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticCommutation
public import HodgeLean.Foundations.Program.G34Native.CubicQuadraticAction

@[expose] public section

/-! # The period-level quadratic equation from cubic isotypic support -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained holomorphic group action on the integral periods as a monoid homomorphism.
Source: Birkenhake–Lange, Complex Abelian Varieties, §11.4; `b4_latticeAct_mul`. -/
def curvePeriodAction {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) : G →* AddMonoid.End (b3_periodLattice ℂ D.C) where
  toFun := b4_latticeAct ℂ
  map_one' := b4_latticeAct_one D.holomorphic_action
  map_mul' := b4_latticeAct_mul D.holomorphic_action

/-- The fixed integral quadratic numerator is the difference of the two cubic period actions.
Source: G34 Lemma 3.3; `printedQuadraticCoefficient_end` and the scalar word's cube identity. -/
theorem printedQuadraticCoefficient_cubic {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) :
    b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient =
      curvePeriodAction D printedQuadraticScalar -
        (curvePeriodAction D printedQuadraticScalar) ^ 2 := by
  have hi : printedQuadraticScalar⁻¹ = printedQuadraticScalar ^ 2 :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, printedQuadraticScalar_cube])
  have he : b4_latticeAct ℂ (C := D.C) printedQuadraticScalar⁻¹ =
      (curvePeriodAction D printedQuadraticScalar) ^ 2 := by
    change curvePeriodAction D printedQuadraticScalar⁻¹ = _
    exact (congrArg (curvePeriodAction D) hi).trans
      (map_pow (curvePeriodAction D) printedQuadraticScalar 2)
  exact (printedQuadraticCoefficient_end D).trans
    (congrArg (fun f : b3_periodLattice ℂ D.C →+ b3_periodLattice ℂ D.C ↦
      b4_latticeAct ℂ printedQuadraticScalar - f) he)

local instance quadraticSupportPeriodsFinite {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) :
    Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)

local instance quadraticSupportPeriodsFree {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) :
    Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- A numerator supported on the nontrivial cubic summands has the required quadratic
square on its saturated period lattice, for this same cover and the fixed integral generator.
Source: G34 Lemma 3.3; Serre, §6; Birkenhake–Lange, §§5.3, 12.1. -/
theorem printedQuadraticCoefficient_sq_on_projector {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) (a : PrintedReflectionGroup → ℤ)
    (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ x : b3_periodLattice ℂ D.C,
      b4_groupEnd ℂ a x +
      b4_latticeAct ℂ printedQuadraticScalar (b4_groupEnd ℂ a x) +
      b4_latticeAct ℂ printedQuadraticScalar
        (b4_latticeAct ℂ printedQuadraticScalar (b4_groupEnd ℂ a x)) = 0)
    (x : projectorLattice (b4_groupEnd ℂ (C := D.C) a) N) :
    b4_groupEnd ℂ printedQuadraticCoefficient
      (b4_groupEnd ℂ printedQuadraticCoefficient x) =
        (-3 : ℤ) • (x : b3_periodLattice ℂ D.C) := by
  letI : Module.IsTorsionFree ℤ (b3_periodLattice ℂ D.C) := inferInstance
  rw [printedQuadraticCoefficient_cubic D]
  apply cubic_difference_square_on_projector _ _ N hN _ ha x
  change (curvePeriodAction D printedQuadraticScalar) ^ 3 = 1
  exact (map_pow (curvePeriodAction D) printedQuadraticScalar 3).symm.trans
    ((congrArg (curvePeriodAction D) printedQuadraticScalar_cube).trans (map_one (curvePeriodAction D)))

#print axioms printedQuadraticCoefficient_cubic
#print axioms printedQuadraticCoefficient_sq_on_projector
end HodgeLean.Foundations.Program.G34Native
