module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateChartStrip
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateUntwistHolomorphic
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCompactDualChartHolomorphic

@[expose] public section


/-! # Holomorphic fixed coordinates on actual untwist strips -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- A recovered fixed cell chart of a holomorphic flag family has
holomorphic matrix coordinates throughout its open domain.
Source: Carlson--Müller-Stach--Peters, Period Mappings and Period Domains,
§4.3; the inverse cell formula in `boundary_compactDual_chart_differentiable`. -/
theorem boundary_recovered_cell_differentiable
    {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
    {w : ℤ} {Q : LinearMap.BilinForm ℚ H} {f : ℤ → ℕ}
    {G C : d1b_Flag H} (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ w * Q y x)
    (hG : G ∈ d1b_CompactDual w Q f) (hC : C ∈ d1b_CompactDual w Q f)
    (ho : d1b_IsOpposite w G C)
    (Φ : ℂ → d1b_Flag H) (Y : ℂ → d1b_nilCoord Q C)
    {U : Set ℂ} (hU : IsOpen U)
    (hrec : ∀ u ∈ U, d1b_cell G (Y u : _) = Φ u)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun u ↦ Φ u p) U) :
    DifferentiableOn ℂ (fun u ↦ (d1b_chartInv Q G C (Φ u)).1) U := by
  have hrange := d1b_range_cell w Q f hQ hs hG hC ho
  apply boundary_compactDual_chart_differentiable hG hC ho Φ hU
  · intro u hu
    have hm : Φ u ∈ Set.range (fun y : d1b_nilCoord Q C ↦ d1b_cell G (y : _)) :=
      ⟨Y u, hrec u hu⟩
    rw [hrange] at hm
    exact hm.1
  · intro u hu
    have hm : Φ u ∈ Set.range (fun y : d1b_nilCoord Q C ↦ d1b_cell G (y : _)) :=
      ⟨Y u, hrec u hu⟩
    rw [hrange] at hm
    exact hm.2
  · exact hΦ

#print axioms boundary_recovered_cell_differentiable

/-- Bounded strip coordinates of the actual coordinate untwist are
holomorphic as matrices, in the same fixed marking used for their bound.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16)--(8.17). -/
theorem boundary_coordinateChart_differentiable_strip {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (i : Fin n)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
    (R : ℝ) (hR : R ≤ (z i).im)
    (hrec : ∀ u : ℂ, |u.im| < R →
      d1b_cell (boundary_lifted V z₀ z₀) (boundary_coordinateChart V z₀ z i g u : _) =
        d1b_act g (boundary_coordinateUntwist V z₀ z i u)) :
    DifferentiableOn ℂ (fun u ↦ (boundary_coordinateChart V z₀ z i g u).1)
      {u : ℂ | |u.im| < R} := by
  have h₀ := boundary_lifted_mem_periodDomain V z₀ z₀
  have hC := d1b_conj_mem V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀
  apply boundary_recovered_cell_differentiable h₀.1.nondegenerate h₀.1.symm
    (d1b_periodDomain_subset_compactDual _ _ _ h₀) hC.1 hC.2
    (fun u ↦ d1b_act g (boundary_coordinateUntwist V z₀ z i u))
    (boundary_coordinateChart V z₀ z i g)
    (isOpen_lt Complex.continuous_im.abs continuous_const) hrec
  intro p
  apply boundary_holomorphicFamily_linearEquiv g _ _
  have hsub : {u : ℂ | |u.im| < R} ⊆ {u : ℂ | 0 < ((z i : ℂ) + u).im} := by
    intro u hu
    change |u.im| < R at hu
    have hi := (abs_lt.mp hu).1
    change 0 < ((z i : ℂ) + u).im
    simp only [Complex.add_im, UpperHalfPlane.coe_im]
    linarith
  intro u hu
  obtain ⟨O, hO, huO, hOW, k, σ, hσ, hspan⟩ :=
    boundary_coordinateUntwist_holomorphic V z₀ z i p u (hsub hu)
  refine ⟨O ∩ {u : ℂ | |u.im| < R},
    hO.inter (isOpen_lt Complex.continuous_im.abs continuous_const),
    ⟨huO, hu⟩, Set.inter_subset_right, k, σ, ?_, ?_⟩
  · exact fun j ↦ (hσ j).mono Set.inter_subset_left
  · exact fun v hv ↦ hspan v hv.1

#print axioms boundary_coordinateChart_differentiable_strip
end HodgeLean.Foundations.Program
