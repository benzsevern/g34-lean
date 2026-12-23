module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeo
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualJointMark

@[expose] public section

/-!
# Pins at the geometric slit pin (Leray chain S, unit G5a): definitions

- `diagonalFlatEquiv D Φ`: the scalar extension `Φ_ref ⊗ ℂ` of a flat isomorphism
  `Φ : L' ≅ D.variation.L` at the diagonal reference fibre, typed as a map between the fibres on
  which `marked_diagonal_operator (dataTransfer D Φ)` and `marked_diagonal_operator D` act.
- `curvePinTransfer P Φ c`: a curve period-mark pin over `P`, read over `pinTransfer P Φ`. The
  carried pin has the same radius and reference, hence the same selected cover index, so the marks
  and their operator law are copied unchanged.

Assembly instrument: definitions only.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped TensorProduct

namespace HodgeLean.Papers.G34.G34ActualPinsGeoCells

open G34ActualPinsGeo

/-- The scalar extension `Φ_ref ⊗ ℂ` of `Φ : L' ≅ D.variation.L` at the diagonal reference fibre
`boundary_cover 17 (fun _ ↦ D.reference)`, typed as a map from the fibre of the diagonal variation
of `dataTransfer D Φ` to that of `D` (the two reference parameters agree by definition). Source:
Deligne, LNM 163 (1970), ch. I, §1 (transport of structure along an isomorphism of local systems,
citation not checked against the text); `d1_LocalSystem.FlatIso.cEquiv`; Mathlib
`LinearEquiv.baseChange`. -/
def diagonalFlatEquiv {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) :
    (marked_diagonal_variation (dataTransfer D Φ)).L.cFiber (e1_cover (dataTransfer D Φ).reference)
      ≃ₗ[ℂ] (marked_diagonal_variation D).L.cFiber (e1_cover D.reference) :=
  Φ.cEquiv (boundary_cover 17 (fun _ ↦ D.reference))

example {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s) :
    (marked_diagonal_variation (dataTransfer D (d1_LocalSystem.FlatIso.refl _))).L.cFiber
        (e1_cover D.reference) ≃ₗ[ℂ]
      (marked_diagonal_variation D).L.cFiber (e1_cover D.reference) :=
  diagonalFlatEquiv D (d1_LocalSystem.FlatIso.refl _)

set_option maxHeartbeats 400000 in
/-- **A curve period-mark pin carried to `pinTransfer P Φ`.** The carried slit pin has the radius
and reference of `P` (`dataTransfer` copies them), so its selected cover index is that of `P` and
the marks `c.mark` with their operator law `c.mark_operator` are reused as they are.
Source: `G34CurvePeriodMarkPin` (G34 v1.5, §8.1, Lemma 8.2 and Appendix A, as cited at the
structure in `Assembly/PeriodMap.lean`); `pinTransfer`, `dataTransfer`. -/
def curvePinTransfer (P : G34SlitComparisonPin) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) : G34CurvePeriodMarkPin (pinTransfer P Φ) where
  mark := c.mark
  mark_operator := c.mark_operator

example (P : G34SlitComparisonPin) (c : G34CurvePeriodMarkPin P) :
    G34CurvePeriodMarkPin (pinTransfer P (d1_LocalSystem.FlatIso.refl _)) :=
  curvePinTransfer P _ c

end HodgeLean.Papers.G34.G34ActualPinsGeoCells
