module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPeriodicStrip

@[expose] public section

/-! # Finite matrix form of periodic strip decay -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- The scalar periodic strip estimate controls the full supremum norm of
a finite matrix derivative, including matrices with an empty index type.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.17), entrywise Cauchy estimate. -/
theorem boundary_periodic_matrix_strip_deriv_decay
    {α β : Type*} [Fintype α] [Fintype β]
    (F : ℂ → α → β → ℂ) (h M : ℝ) (hh : 2 ≤ h) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {u : ℂ | |u.im| < h})
    (hper : Function.Periodic F 1)
    (hb : ∀ u : ℂ, |u.im| < h → ‖F u‖ ≤ M) :
    ‖deriv F 0‖ ≤ 8 * M * Real.exp (-(Real.log 2 / 4) * h) := by
  have hU : IsOpen {u : ℂ | |u.im| < h} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have h0 : (0 : ℂ) ∈ {u : ℂ | |u.im| < h} := by
    change |(0 : ℂ).im| < h
    simp only [Complex.zero_im, abs_zero]
    linarith
  have hFd : DifferentiableAt ℂ F 0 := (hF 0 h0).differentiableAt (hU.mem_nhds h0)
  have hr : 0 ≤ 8 * M * Real.exp (-(Real.log 2 / 4) * h) := by positivity
  rw [deriv_pi (fun a ↦ differentiableAt_pi.mp hFd a)]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro a
  rw [deriv_pi (fun b ↦ differentiableAt_pi.mp (differentiableAt_pi.mp hFd a) b)]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro b
  apply boundary_periodic_strip_deriv_decay _ h M hh hM
    (differentiableOn_pi.mp (differentiableOn_pi.mp hF a) b)
  · intro u
    exact congrArg (fun A : (α → β → ℂ) ↦ A a b) (hper u)
  · intro u hu
    exact ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ a)).trans (hb u hu)

#print axioms boundary_periodic_matrix_strip_deriv_decay

/-- On the middle half of a bounded periodic strip, changes from the
central value are exponentially small times the distance to the centre.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.17); integration of
Cauchy's derivative estimate along the straight segment. -/
theorem boundary_periodic_matrix_strip_variation
    {α β : Type*} [Fintype α] [Fintype β]
    (F : ℂ → α → β → ℂ) (h M : ℝ) (hh : 4 ≤ h) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {u : ℂ | |u.im| < h})
    (hper : Function.Periodic F 1)
    (hb : ∀ u : ℂ, |u.im| < h → ‖F u‖ ≤ M)
    (u : ℂ) (hu : |u.im| < h / 2) :
    ‖F u - F 0‖ ≤ 8 * M * Real.exp (-(Real.log 2 / 8) * h) * ‖u‖ := by
  let S : Set ℂ := {v : ℂ | |v.im| < h / 2}
  have hSo : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hS : S ⊆ {v : ℂ | |v.im| < h} := fun v hv ↦ by
    change |v.im| < h / 2 at hv
    change |v.im| < h
    linarith
  have hFd : ∀ v ∈ S, DifferentiableAt ℂ F v := fun v hv ↦
    (hF v (hS hv)).differentiableAt
      ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (hS hv))
  have hd : ∀ v ∈ S, ‖deriv F v‖ ≤ 8 * M * Real.exp (-(Real.log 2 / 8) * h) := by
    intro v hv
    have hshift : ∀ w : ℂ, |w.im| < h / 2 → |(v + w).im| < h := by
      intro w hw
      have htri : |v.im + w.im| ≤ |v.im| + |w.im| := by
        simpa only [Real.norm_eq_abs] using norm_add_le v.im w.im
      change |v.im| < h / 2 at hv
      rw [Complex.add_im]
      linarith
    have hG : DifferentiableOn ℂ (fun w : ℂ ↦ F (v + w)) {w : ℂ | |w.im| < h / 2} := by
      apply hF.comp ((differentiableOn_const v).add differentiableOn_id)
      exact hshift
    have hp : Function.Periodic (fun w : ℂ ↦ F (v + w)) 1 := by
      intro w
      simpa only [← add_assoc] using hper (v + w)
    have he := boundary_periodic_matrix_strip_deriv_decay (fun w : ℂ ↦ F (v + w))
      (h / 2) M (by linarith) hM hG hp (fun w hw ↦ hb _ (hshift w hw))
    have hder : deriv (fun w : ℂ ↦ F (v + w)) 0 = deriv F v := by
      have hf : HasDerivAt F (deriv F v) (v + 0) := by
        simpa only [add_zero] using (hFd v hv).hasDerivAt
      have hh' := hf.scomp 0 ((hasDerivAt_id (0 : ℂ)).const_add v)
      simpa only [Function.comp_def, one_smul] using hh'.deriv
    rw [hder] at he
    convert he using 1
    congr 2
    ring
  have hconv : Convex ℝ S := by
    convert (convex_ball (0 : ℝ) (h / 2)).linear_preimage Complex.imCLM.toLinearMap using 1 <;>
      ext v <;> simp [S, Metric.ball, Real.dist_eq]
  have h0 : (0 : ℂ) ∈ S := by
    change |(0 : ℂ).im| < h / 2
    simp only [Complex.zero_im, abs_zero]
    linarith
  simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
    hFd hd hconv h0 hu

#print axioms boundary_periodic_matrix_strip_variation

/-- Periodicity removes the real-coordinate factor from the middle-strip
variation estimate, leaving a bound uniform along each horizontal line.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.17), periodic strip estimate. -/
theorem boundary_periodic_matrix_strip_uniform_variation
    {α β : Type*} [Fintype α] [Fintype β]
    (F : ℂ → α → β → ℂ) (h M : ℝ) (hh : 4 ≤ h) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {u : ℂ | |u.im| < h})
    (hper : Function.Periodic F 1)
    (hb : ∀ u : ℂ, |u.im| < h → ‖F u‖ ≤ M)
    (u : ℂ) (hu : |u.im| < h / 2) :
    ‖F u - F 0‖ ≤ 8 * M * Real.exp (-(Real.log 2 / 8) * h) * (1 + |u.im|) := by
  let k := Int.floor u.re
  have hk₁ : (k : ℝ) ≤ u.re := Int.floor_le u.re
  have hk₂ : u.re < (k : ℝ) + 1 := Int.lt_floor_add_one u.re
  have hre : |(u - (k : ℂ)).re| ≤ 1 := by
    rw [Complex.sub_re, Complex.intCast_re, abs_of_nonneg (by linarith)]
    linarith
  have him : (u - (k : ℂ)).im = u.im := by
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero]
  have hnorm : ‖u - (k : ℂ)‖ ≤ 1 + |u.im| := by
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [him]; linarith)
  have heq : F (u - (k : ℂ)) = F u := by
    simpa only [mul_one] using hper.sub_int_mul_eq k (x := u)
  have hd := boundary_periodic_matrix_strip_variation F h M hh hM hF hper hb
    (u - (k : ℂ)) (by simpa only [him] using hu)
  rw [heq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

#print axioms boundary_periodic_matrix_strip_uniform_variation
end HodgeLean.Foundations.Program
