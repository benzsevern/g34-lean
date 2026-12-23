module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymHodgeProofs
import Mathlib.Tactic.NormNum

/-! Implication from polarized Hodge compatibility of a specified anchor comparison
to the Appendix A action on the actual Prym. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "F" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "P" => (g34h_PrymFamily.fiber F printedCoverBase)
local notation "b₀(" D ")" => (boundary_cover 17 (fun _ ↦ MarkedDiagonalIntegralData.reference D))
local notation "i₀(" D "," s ")" => (s (Subtype.mk _ (MarkedDiagonalIntegralData.chart_mem D b₀(D) (MarkedDiagonalIntegralData.reference_pos D))))
local notation "A(" D "," s ")" => (g34h_PrymFamily.fiber F i₀(D, s))

/-- Read the Weil action of the actual anchor Prym using the polarized Hodge
comparison and the printed coordinates.
Source: G34 v1.5, §2.1 and Appendix A; `markedReferencePrymRationalCoordinates_action`.
Counter-check: at the compact reference the actual branch at label zero is
`(17/2)(1-a) + (7/2)a(1-a) > 0`, where `a = exp(-2π)^6`. The
printed branch at label zero is zero. See `MarkedReferenceSelectorChecks.lean`. -/
theorem markedReferencePrym_hprym_action
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (T : HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1)
    (hprym : MarkedReferencePrymHodge D T)
    (x : HQ A(D, s).X 1) :
    markedReferencePrymRationalCoordinates (T (A(D, s).W.J x)) =
      (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymRationalCoordinates (T x) :=
  markedReferencePrym_hprym_action_aux D T hprym x

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (T : HQ A(D, s).X 1 ≃ₗ[ℚ] HQ (P).X 1)
    (hprym : MarkedReferencePrymHodge D T)
    (x : HQ A(D, s).X 1) :
    markedReferencePrymRationalCoordinates (T (A(D, s).W.J x)) =
      (QuadraticAlgebra.omega : ParabolicK) • markedReferencePrymRationalCoordinates (T x) :=
  markedReferencePrym_hprym_action D T hprym x

-- On the plane of the printed quadratic generator, use opposite signs in the
-- source basis. Here T(a,b) = (a,-b), J_A(a,b) = (3b,-a), and J_P(a,b) = (-3b,a).
example :
    let T : ℚ × ℚ → ℚ × ℚ := fun (a, b) ↦ (a, -b)
    let JA : ℚ × ℚ → ℚ × ℚ := fun (a, b) ↦ (3 * b, -a)
    let JP : ℚ × ℚ → ℚ × ℚ := fun (a, b) ↦ (-3 * b, a)
    let x : ℚ × ℚ := (2, 1)
    T (JA x) = (3, 2) ∧ JP (T x) = (3, 2) ∧ T (JP x) ≠ JP (T x) := by
  norm_num [Prod.mk.injEq]

end HodgeLean.Foundations.Program.G34Native
