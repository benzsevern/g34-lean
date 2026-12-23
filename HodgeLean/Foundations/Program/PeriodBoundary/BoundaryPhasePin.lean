module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHeightClamp

@[expose] public section


/-! # Phase pinning at a positive covering height -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- Pin the indicated coordinates to the positive imaginary axis at a
specified height, retaining all the remaining covering coordinates.
Source: Schmid, Invent. Math. 22 (1973), §4, exponential covering;
vertical upper-half-plane coordinates. -/
def boundary_phasePin {n : ℕ} (z : Fin n → ℍ) (S : Finset (Fin n))
    (t : ℝ) (ht : 0 < t) : Fin n → ℍ :=
  fun j ↦ if j ∈ S then ⟨⟨0, t⟩, ht⟩ else z j

/-- Coordinate comparison bounds simultaneous phase pinning after height
truncation, using only variations of length at most one at height `t`.
Source: finite-coordinate polygon inequality and the fundamental real strip. -/
theorem boundary_phasePin_comparison {n : ℕ} {E : Type*} [PseudoMetricSpace E]
    (f : (Fin n → ℍ) → E) (z : Fin n → ℍ) (S : Finset (Fin n))
    (a t ε : ℝ) (ha : 0 < a) (hat : a ≤ t)
    (hz : ∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im)
    (hhigh : ∀ j ∈ S, t ≤ (z j).im) (hlow : ∀ j ∉ S, (z j).im ≤ t)
    (hε : 0 ≤ ε)
    (hstep : ∀ x : Fin n → ℍ,
      (∀ j, |(x j).re| ≤ 1 ∧ a ≤ (x j).im ∧ (x j).im ≤ t) →
      ∀ i : Fin n, (x i).im = t → ∀ v : ℍ, v.im = t →
      ‖(v : ℂ) - (x i : ℂ)‖ ≤ 1 →
      dist (f x) (f (Function.update x i v)) ≤ ε) :
    dist (f (boundary_heightClamp z t (ha.trans_le hat)))
      (f (boundary_phasePin z S t (ha.trans_le hat))) ≤ n * ε := by
  classical
  let y := boundary_heightClamp z t (ha.trans_le hat)
  let q := boundary_phasePin z S t (ha.trans_le hat)
  have hy (j : Fin n) : (y j).im = if j ∈ S then t else (z j).im := by
    by_cases hj : j ∈ S
    · simp only [y, boundary_heightClamp_im, hj, ↓reduceIte]
      exact min_eq_right (hhigh j hj)
    · simp only [y, boundary_heightClamp_im, hj, ↓reduceIte]
      exact min_eq_left (hlow j hj)
  have hq (j : Fin n) : (q j).im = (y j).im := by
    rw [hy]
    by_cases hj : j ∈ S <;> simp [q, boundary_phasePin, hj]
  have hh := boundary_finite_coordinate_comparison f y q ε ?_
  · simpa only [Fintype.card_fin] using hh
  intro x hx i
  have hxim (j : Fin n) : (x j).im = (y j).im := by
    rcases hx j with hh | hh
    · rw [hh]
    · rw [hh, hq]
  have hxdata : ∀ j, |(x j).re| ≤ 1 ∧ a ≤ (x j).im ∧ (x j).im ≤ t := by
    intro j
    refine ⟨?_, ?_, ?_⟩
    · rcases hx j with hh | hh
      · rw [hh]; exact (hz j).1
      · rw [hh]
        by_cases hj : j ∈ S
        · simp [q, boundary_phasePin, hj]
        · simpa only [q, boundary_phasePin, hj, ↓reduceIte] using (hz j).1
    · rw [hxim]
      exact le_min (hz j).2 hat
    · rw [hxim]
      exact min_le_right _ _
  by_cases hi : i ∈ S
  · have hyi : (y i).im = t := by simp [hy, hi]
    apply hstep x hxdata i ((hxim i).trans hyi) (q i) ((hq i).trans hyi)
    have hre : (q i).re = 0 := by simp [q, boundary_phasePin, hi]
    calc
      _ ≤ |((q i : ℂ) - (x i : ℂ)).re| + |((q i : ℂ) - (x i : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |(x i).re| := by
        change |(q i).re - (x i).re| + |(q i).im - (x i).im| = _
        rw [hre, hq, ← hxim, sub_self, abs_zero, add_zero, zero_sub, abs_neg]
      _ ≤ 1 := (hxdata i).1
  · have hyq : y i = q i := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · simp [y, q, boundary_heightClamp, boundary_phasePin, hi]
      · exact (hq i).symm
    have hxi : x i = q i := (hx i).elim (fun hh ↦ hh.trans hyq) id
    rw [← hxi, Function.update_eq_self, dist_self]
    exact hε

#print axioms boundary_phasePin
#print axioms boundary_phasePin_comparison
end HodgeLean.Foundations.Program
