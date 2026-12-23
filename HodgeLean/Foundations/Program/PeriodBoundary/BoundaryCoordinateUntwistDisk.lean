module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateUntwist
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualPerturbedDisk
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExponentialConjugation

@[expose] public section

/-! # Bounded charts of the actual periodic single coordinate untwist -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

/-- The actual periodic coordinate untwist has uniformly bounded normalized
cell coordinates on disks proportional to its coordinate height.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16). -/
theorem boundary_coordinateUntwist_bounded_disk {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → ∀ u : ℂ, ‖u‖ < c * (z i).im →
          ∃ Y : d1b_nilCoord (V.Q (boundary_cover n z₀)) (d1b_conj (boundary_lifted V z₀ z₀)),
            ‖Y‖ < r ∧ d1b_cell (boundary_lifted V z₀ z₀) (Y : _) =
              d1b_act g (boundary_coordinateUntwist V z₀ z i u) := by
  obtain ⟨c, hc, hchalf, hb⟩ := boundary_actual_perturbed_coordinate_disk hn V z₀ hT r hr
  refine ⟨c, hc, hchalf, ?_⟩
  intro z
  obtain ⟨g, hgQ, hgz, hg⟩ := hb z
  refine ⟨g, hgQ, hgz, ?_⟩
  intro i hy u hu
  have him : 0 < ((z i : ℂ) + u).im := by
    have h1 := (abs_le.mp (Complex.abs_im_le_norm u)).1
    have h2 := mul_le_mul_of_nonneg_right hchalf (z i).im_pos.le
    simp only [Complex.add_im, UpperHalfPlane.coe_im]
    linarith [(z i).im_pos]
  let v := UpperHalfPlane.ofComplex ((z i : ℂ) + u)
  have hv : (v : ℂ) = (z i : ℂ) + u := by
    simp only [v, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  have hdist : dist (z i : ℂ) (v : ℂ) < c * (z i).im := by
    rw [hv, dist_eq_norm]
    simpa only [sub_add_cancel_left, norm_neg] using hu
  obtain ⟨Y, hY, heq⟩ := hg i hy v hdist u hu
  refine ⟨Y, hY, ?_⟩
  rw [heq]
  funext p
  change ((boundary_lifted V z₀ (Function.update z i v) p).map g.toLinearMap).map _ =
    ((boundary_lifted V z₀ (Function.update z i v) p).map
      (e1_expNil (((v : ℂ) - (z i : ℂ)) •
        (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ))).map g.toLinearMap
  rw [boundary_expNil_map_conjugate, hv, add_sub_cancel_left]

#print axioms boundary_coordinateUntwist_bounded_disk
end HodgeLean.Foundations.Program
