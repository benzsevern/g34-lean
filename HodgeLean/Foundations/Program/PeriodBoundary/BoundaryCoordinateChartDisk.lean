module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateChart
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateUntwistDisk

@[expose] public section


/-! # Chosen fixed chart coordinates on actual periodic untwist disks -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The original chosen inverse cell chart recovers the bounded coordinates
of the actual periodic coordinate untwist, uniformly on growing disks.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16); injectivity of the
nilpotent cell embedding. -/
theorem boundary_coordinateChart_bounded_disk {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → ∀ u : ℂ, ‖u‖ < c * (z i).im →
          ‖boundary_coordinateChart V z₀ z i g u‖ < r ∧
          d1b_cell (boundary_lifted V z₀ z₀) (boundary_coordinateChart V z₀ z i g u : _) =
            d1b_act g (boundary_coordinateUntwist V z₀ z i u) := by
  obtain ⟨c, hc, hhalf, hb⟩ := boundary_coordinateUntwist_bounded_disk hn V z₀ hT r hr
  have h₀ := boundary_lifted_mem_periodDomain V z₀ z₀
  have hC := d1b_conj_mem V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀
  have he := d1b_isEmbedding_cell V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀.1.nondegenerate h₀.1.symm
    (d1b_periodDomain_subset_compactDual _ _ _ h₀) hC.1 hC.2
  refine ⟨c, hc, hhalf, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hg⟩ := hb z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro i hy u hu
  obtain ⟨Y, hY, heq⟩ := hg i hy u hu
  have hinv : boundary_coordinateChart V z₀ z i g u = Y := by
    unfold boundary_coordinateChart
    rw [← heq]
    exact Function.leftInverse_invFun he.injective Y
  rw [hinv]
  exact ⟨hY, heq⟩

#print axioms boundary_coordinateChart_bounded_disk
end HodgeLean.Foundations.Program
