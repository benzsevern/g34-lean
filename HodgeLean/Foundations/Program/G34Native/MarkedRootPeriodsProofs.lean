module

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsDefs

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_slit_rational_operator_reference_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference))
      D.reference_pos).baseChange ℂ = marked_diagonal_operator D := by
  unfold marked_slit_rational_operator
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  rfl

theorem marked_slit_rational_operator_preserves_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    ∀ x ∈ D.variation.F 1 b,
      (marked_slit_rational_operator D b hb).baseChange ℂ x ∈ D.variation.F 1 b := by
  intro x hx
  let P := markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s ⟨_, D.chart_mem b hb⟩)
  let e := D.compare b hb
  let ec := e.toLinearMap.baseChange ℂ
  let inv := e.symm.toLinearMap.baseChange ℂ
  have hF : (D.variation.F 1 b).map ec = b60c_F P := D.compare_filtration b hb
  have hx' : ec x ∈ b60c_F P :=
    hF ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hpres : (b60c_F P).map (P.W.J.baseChange ℂ) ≤ b60c_F P :=
    P.W.preserves (1, 0)
  have hJ : P.W.J.baseChange ℂ (ec x) ∈ (D.variation.F 1 b).map ec := by
    rw [hF]
    exact hpres (Submodule.mem_map.mpr ⟨ec x, hx', rfl⟩)
  obtain ⟨y, hy, hEq⟩ := Submodule.mem_map.mp hJ
  have hinv : inv.comp ec = LinearMap.id := by
    change (e.symm.toLinearMap.baseChange ℂ).comp (e.toLinearMap.baseChange ℂ) = _
    rw [← LinearMap.baseChange_comp]
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    rw [he, LinearMap.baseChange_id]
  unfold marked_slit_rational_operator
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  change inv (P.W.J.baseChange ℂ (ec x)) ∈ D.variation.F 1 b
  rw [← hEq, ← LinearMap.comp_apply, hinv, LinearMap.id_apply]
  exact hy

end HodgeLean.Foundations.Program.G34Native
