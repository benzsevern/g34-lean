module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDeck
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistHolomorphic
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedCompactDual
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift

@[expose] public section


/-! # Descent of the actual simultaneous untwist -/
noncomputable section
open Manifold
open scoped UpperHalfPlane TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

/-- Coordinate invariance under the deck generator gives invariance under
all integral shifts in that coordinate.
Source: Schmid, Invent. Math. 22 (1973), §4, the covering group. -/
theorem boundary_untwisted_coordinate_int {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (z : Fin n → ℍ) (i : Fin n) (m : ℤ) (p : ℤ) :
    boundary_untwisted V z₀ (Function.update z i ((m : ℝ) +ᵥ z i)) p =
      boundary_untwisted V z₀ z p := by
  classical
  let f := fun t : ℝ ↦ boundary_untwisted V z₀ (Function.update z i (t +ᵥ z i)) p
  have hf : Function.Periodic f 1 := by
    intro t
    have h := boundary_actual_untwisted_deck V z₀ hT i (Function.update z i (t +ᵥ z i)) p
    simpa [f, boundary_polydiscDeck, vadd_vadd, add_comm] using h
  simpa only [f, mul_one, zero_vadd, Function.update_eq_self] using hf.int_mul_eq m

#print axioms boundary_untwisted_coordinate_int

/-- The actual untwist is invariant under simultaneous integral translations
in all coordinates of the specified product cover.
Source: Schmid, Invent. Math. 22 (1973), §4, the covering group. -/
theorem boundary_untwisted_product_int {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (z : Fin n → ℍ) (m : Fin n → ℤ) (p : ℤ) :
    boundary_untwisted V z₀ (fun j ↦ (m j : ℝ) +ᵥ z j) p =
      boundary_untwisted V z₀ z p := by
  classical
  have hs (s : Finset (Fin n)) :
      boundary_untwisted V z₀ (fun j ↦ if j ∈ s then (m j : ℝ) +ᵥ z j else z j) p =
        boundary_untwisted V z₀ z p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let w := fun j ↦ if j ∈ s then (m j : ℝ) +ᵥ z j else z j
      have he : (fun j ↦ if j ∈ insert i s then (m j : ℝ) +ᵥ z j else z j) =
          Function.update w i ((m i : ℝ) +ᵥ w i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [w, hi]
        · simp [w, Finset.mem_insert, hj, Function.update_of_ne hj]
      rw [he, boundary_untwisted_coordinate_int V z₀ hT w i (m i) p]
      exact ih
  simpa only [Finset.mem_univ, if_true] using hs Finset.univ

#print axioms boundary_untwisted_product_int

/-- Replacing any covering point by the specified principal lift of its
image leaves the actual untwisted Hodge step unchanged.
Source: Schmid, Invent. Math. 22 (1973), §4, descent of the untwisted flag. -/
theorem boundary_untwisted_principalLift_cover {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (z : Fin n → ℍ) (p : ℤ) :
    boundary_untwisted V z₀ (boundary_principalLift (boundary_cover n z)) p =
      boundary_untwisted V z₀ z p := by
  classical
  choose m hm using fun j : Fin n ↦
    Function.Periodic.qParam_left_inv_mod_period (h := 1) (by norm_num) (z j : ℂ)
  have he : boundary_principalLift (boundary_cover n z) = fun j ↦ (m j : ℝ) +ᵥ z j := by
    funext j
    apply UpperHalfPlane.ext
    change Function.Periodic.invQParam 1 (Function.Periodic.qParam 1 (z j : ℂ)) =
      ((m j : ℝ) : ℂ) + (z j : ℂ)
    simpa only [Complex.ofReal_one, mul_one, Complex.ofReal_intCast, add_comm] using hm j
  rw [he]
  exact boundary_untwisted_product_int V z₀ hT z m p

#print axioms boundary_untwisted_principalLift_cover

/-- The actual untwisted flag on the punctured polydisc, specified using
principal lifts and the original common rational reference marking.
Source: Schmid, Invent. Math. 22 (1973), §4, the map ψ in (4.12). -/
def boundary_descendedUntwist {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (u : boundary_punctured n) (p : ℤ) : Submodule ℂ (V.L.cFiber (boundary_cover n z₀)) :=
  boundary_untwisted V z₀ (boundary_principalLift u) p

#print axioms boundary_descendedUntwist

/-- Pulling the specified descended flag back along the actual product
cover recovers the original simultaneous untwist exactly.
Source: Schmid, Invent. Math. 22 (1973), §4, descent of ψ in (4.12). -/
theorem boundary_descendedUntwist_cover {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (z : Fin n → ℍ) (p : ℤ) :
    boundary_descendedUntwist V z₀ (boundary_cover n z) p = boundary_untwisted V z₀ z p := by
  exact boundary_untwisted_principalLift_cover V z₀ hT z p

#print axioms boundary_descendedUntwist_cover
end HodgeLean.Foundations.Program
