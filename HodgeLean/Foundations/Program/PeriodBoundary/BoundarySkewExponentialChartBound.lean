module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExponentialChartBound
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryComplexFlagAction

@[expose] public section

/-! # Bounded charts for small polarization-skew exponential perturbations -/
noncomputable section
open Module Set Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- A small polarization-skew nilpotent exponential acting on a small cell
coordinate stays in a prescribed bounded part of that same cell.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.14)--(8.16). -/
theorem boundary_skew_exp_cell_bound
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    (hQ : Q.Nondegenerate) (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x)
    {G₀ C : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (hC : C ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Module.End ℂ (ℂ ⊗[ℚ] V)) (Y : d1b_nilCoord Q C),
      IsNilpotent A → (∀ x y, Q.baseChange ℂ (A x) y + Q.baseChange ℂ x (A y) = 0) →
      ‖d1b_endCoord V A‖ < δ → ‖Y‖ < δ →
      ∃ Z : d1b_nilCoord Q C, ‖Z‖ < r ∧ d1b_cell G₀ (Z : _) =
        fun p ↦ (d1b_cell G₀ (Y : _) p).map (e1_expNil A) := by
  obtain ⟨δ, hδ, hb⟩ := boundary_exp_cell_bound n Q f hQ hs h₀ hC ho r hr
  refine ⟨δ, hδ, ?_⟩
  intro A Y hA hskew hAδ hYδ
  let e := LinearEquiv.ofBijective (e1_expNil A)
    ((Module.End.isUnit_iff _).mp (LimitMixedHodgeTop2.expNil_isUnit hA))
  have he : ∀ x y, Q.baseChange ℂ (e x) (e y) = Q.baseChange ℂ x y := by
    change ∀ x y, Q.baseChange ℂ (e1_expNil A x) (e1_expNil A y) = Q.baseChange ℂ x y
    exact LimitMixedHodgeTop2.expNil_isometry_complex _ hA hskew
  have hmem := boundary_complex_isometry_mem_compactDual n Q f e he
    (d1b_cell_mem n Q f h₀ hC Y)
  change (fun p ↦ (d1b_cell G₀ (Y : _) p).map (e1_expNil A)) ∈
    d1b_CompactDual n Q f at hmem
  have hb' := hb (d1b_endCoord V A) Y
  simp only [LinearEquiv.symm_apply_apply] at hb'
  exact hb' hA hAδ hYδ hmem

#print axioms boundary_skew_exp_cell_bound
end HodgeLean.Foundations.Program
