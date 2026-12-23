module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPhasePin
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDescent

@[expose] public section


/-! # Continuous interior base maps for phase-pinned coordinates -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Replace the selected base coordinates by the positive radial value
at a fixed covering height, retaining the other complex coordinates.
Source: Schmid, Invent. Math. 22 (1973), §4, exponential covering. -/
def boundary_basePin {n : ℕ} (S : Finset (Fin n)) (t : ℝ)
    (u : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ if j ∈ S then (Real.exp (-2 * Real.pi * t) : ℂ) else u j

/-- Pinning base coordinates at a fixed height is a continuous ambient map.
Source: continuity of coordinate projections and constant maps. -/
theorem boundary_basePin_continuous {n : ℕ} (S : Finset (Fin n)) (t : ℝ) :
    Continuous (boundary_basePin S t) := by
  apply continuous_pi
  intro j
  by_cases hj : j ∈ S
  · simpa only [boundary_basePin, hj, ↓reduceIte] using
      (continuous_const : Continuous (fun _ : Fin n → ℂ ↦ (Real.exp (-2 * Real.pi * t) : ℂ)))
  · simpa only [boundary_basePin, hj, ↓reduceIte] using
      (continuous_apply (A := fun _ : Fin n ↦ ℂ) j)

/-- The positive radial value at a positive height lies in the punctured unit disc.
Source: Mathlib `Real.exp_pos`, `Real.exp_lt_one_iff`. -/
theorem boundary_basePin_radial_mem (t : ℝ) (ht : 0 < t) :
    0 < ‖(Real.exp (-2 * Real.pi * t) : ℂ)‖ ∧
      ‖(Real.exp (-2 * Real.pi * t) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])⟩

/-- Pinning precisely the vanishing coordinates takes every point of the
unit polydisc to an interior point of the punctured polydisc.
Source: the exponential covering and positivity of its radial parameter. -/
theorem boundary_basePin_mem {n : ℕ} (S : Finset (Fin n)) (t : ℝ) (ht : 0 < t)
    (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ < 1)
    (hS : ∀ j, j ∈ S ↔ x j = 0) :
    boundary_basePin S t x ∈ boundary_punctured n := by
  intro j
  change 0 < ‖boundary_basePin S t x j‖ ∧ ‖boundary_basePin S t x j‖ < 1
  by_cases hj : j ∈ S
  · simpa only [boundary_basePin, hj, ↓reduceIte] using boundary_basePin_radial_mem t ht
  · simp only [boundary_basePin, hj, ↓reduceIte]
    exact ⟨norm_pos_iff.mpr (fun hh ↦ hj ((hS j).mpr hh)), hx j⟩

/-- Pinning the covering coordinates agrees literally with the continuous
interior base map after applying the specified exponential cover.
Source: Schmid, Invent. Math. 22 (1973), §4, exponential covering. -/
theorem boundary_cover_phasePin {n : ℕ} (u : boundary_punctured n)
    (S : Finset (Fin n)) (t : ℝ) (ht : 0 < t) :
    (boundary_cover n (boundary_phasePin (boundary_principalLift u) S t ht)).val =
      boundary_basePin S t u.val := by
  funext j
  by_cases hj : j ∈ S
  · change Function.Periodic.qParam 1
        (boundary_phasePin (boundary_principalLift u) S t ht j : ℂ) = _
    simp only [boundary_phasePin, boundary_basePin, hj, ↓reduceIte]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [Complex.ofReal_exp]
    congr 1
    apply Complex.ext <;> simp <;> ring
  · have hh := congrArg (fun v : boundary_punctured n ↦ v.val j)
      (boundary_cover_principalLift u)
    simpa only [boundary_cover, ContinuousMap.coe_mk, boundary_phasePin, boundary_basePin,
      hj, ↓reduceIte] using hh

#print axioms boundary_basePin
#print axioms boundary_basePin_continuous
#print axioms boundary_basePin_radial_mem
#print axioms boundary_basePin_mem
#print axioms boundary_cover_phasePin
end HodgeLean.Foundations.Program
