module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotenceProofs

/-! Implication from a comparison of plumbing-meridian transport on the full rational
reference fibre with the printed action. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped Matrix TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Transfer the square-zero increment from the printed logarithm to the rational
reference fibre in a single marking for all meridians.
Source: G34 v1.5, Lemma 8.2 and Appendix A (signed local logarithms and (H1));
`g34b_h1`. -/
theorem marked_plumbing_monodromy_sq_zero_of_rational_comparison
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (e : D.variation.L.fiber (boundary_cover 17 (fun _ ↦ D.reference)) ≃ₗ[ℚ]
      (Fin 4 ⊕ Fin 4 → ParabolicK))
    (m : Fin 17 → ℤ)
    (htransport : ∀ j x,
      e (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) =
        e x + (m j : ParabolicK) • Matrix.toLin' (g34b_N j) (e x)) :
    ∀ j : Fin 17,
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0 :=
  marked_plumbing_monodromy_sq_zero_of_rational_comparison_aux D e m htransport

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (e : D.variation.L.fiber (boundary_cover 17 (fun _ ↦ D.reference)) ≃ₗ[ℚ]
      (Fin 4 ⊕ Fin 4 → ParabolicK))
    (m : Fin 17 → ℤ)
    (htransport : ∀ j x,
      e (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) =
        e x + (m j : ParabolicK) • Matrix.toLin' (g34b_N j) (e x)) :
    ∀ j : Fin 17,
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0 :=
  marked_plumbing_monodromy_sq_zero_of_rational_comparison D e m htransport

end HodgeLean.Foundations.Program.G34Native
