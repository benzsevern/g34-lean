module

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsProofs

/-! Implication from the marked integral comparison on the positive slit to
the rational action’s reference identification and preservation of the slit
filtration. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Identify the complexification of the rational slit operator in the reference fibre.
Source: G34 v1.5, Lemma 3.3; `marked_diagonal_operator`. -/
theorem marked_slit_rational_operator_reference
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference))
      D.reference_pos).baseChange ℂ = marked_diagonal_operator D :=
  marked_slit_rational_operator_reference_aux D

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference))
      D.reference_pos).baseChange ℂ = marked_diagonal_operator D :=
  marked_slit_rational_operator_reference D

/-- Transport preservation of the marked Prym Hodge step to the slit VHS.
Source: G34 v1.5, Lemma 3.3; `MarkedDiagonalIntegralData.compare_filtration`. -/
theorem marked_slit_rational_operator_preserves
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    ∀ x ∈ D.variation.F 1 b,
      (marked_slit_rational_operator D b hb).baseChange ℂ x ∈ D.variation.F 1 b :=
  marked_slit_rational_operator_preserves_aux D b hb

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    ∀ x ∈ D.variation.F 1 b,
      (marked_slit_rational_operator D b hb).baseChange ℂ x ∈ D.variation.F 1 b :=
  marked_slit_rational_operator_preserves D b hb

end HodgeLean.Foundations.Program.G34Native
