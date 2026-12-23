module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicTuple

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped Matrix TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_plumbing_monodromy_sq_zero_of_rational_comparison_aux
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
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0 := by
  intro j
  let increment := (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1
  have hIncrement (x : D.variation.L.fiber (boundary_cover 17 (fun _ ↦ D.reference))) :
      e (increment x) = (m j : ParabolicK) • Matrix.toLin' (g34b_N j) (e x) := by
    change e (boundary_monodromy D.variation (fun _ ↦ D.reference) j x - x) = _
    rw [map_sub, htransport j x, add_sub_cancel_left]
  change increment ^ 2 = 0
  apply LinearMap.ext
  intro x
  change increment (increment x) = 0
  apply e.injective
  rw [map_zero, hIncrement (increment x), hIncrement x, map_smul]
  have hSquare : Matrix.toLin' (g34b_N j) (Matrix.toLin' (g34b_N j) (e x)) = 0 := by
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, g34b_h1 j j, Matrix.zero_mulVec]
  rw [hSquare, smul_zero, smul_zero]

#print axioms marked_plumbing_monodromy_sq_zero_of_rational_comparison_aux

end HodgeLean.Foundations.Program.G34Native
