module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateUntwistDeck

@[expose] public section

/-! # The actual single coordinate untwist in complex coordinates -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

/-- The actual single-coordinate untwist relative to its covering centre.
The total upper-half-plane projection is constant on its nonpositive
imaginary region; on the positive region this is the usual coordinate map.
Source: Schmid, Invent. Math. 22 (1973), §8, the periodic map of (8.16). -/
def boundary_coordinateUntwist {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (i : Fin n) (u : ℂ) :
    d1b_Flag (V.L.fiber (boundary_cover n z₀)) :=
  let v := UpperHalfPlane.ofComplex ((z i : ℂ) + u)
  fun p ↦ (boundary_lifted V z₀ (Function.update z i v) p).map
    (e1_expNil (((v : ℂ) - (z i : ℂ)) •
      (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ))

/-- The actual single-coordinate untwist is one-periodic as a total map in
its complex coordinate. On the upper-half-plane region this is actual deck
cancellation.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16). -/
theorem boundary_coordinateUntwist_periodic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) (i : Fin n) :
    Function.Periodic (boundary_coordinateUntwist V z₀ z i) 1 := by
  intro u
  by_cases h : 0 < ((z i : ℂ) + u).im
  · have h' : 0 < ((z i : ℂ) + (u + 1)).im := by simpa using h
    have hv : UpperHalfPlane.ofComplex ((z i : ℂ) + (u + 1)) =
        (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex ((z i : ℂ) + u) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h', UpperHalfPlane.coe_vadd,
        UpperHalfPlane.ofComplex_apply_of_im_pos h]
      push_cast
      ring
    unfold boundary_coordinateUntwist
    rw [hv]
    funext p
    exact boundary_actual_coordinate_untwist_deck V z₀ z hT i _ p
  · have h' : ((z i : ℂ) + (u + 1)).im ≤ 0 := by simpa using le_of_not_gt h
    have hv := UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos h' (le_of_not_gt h)
    simp only [boundary_coordinateUntwist, hv]
    rfl

#print axioms boundary_coordinateUntwist
#print axioms boundary_coordinateUntwist_periodic
end HodgeLean.Foundations.Program
