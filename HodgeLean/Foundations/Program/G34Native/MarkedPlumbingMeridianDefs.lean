module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlas

@[expose] public section

noncomputable section
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- The rotating chart coordinate makes one counterclockwise turn from one.
Source: G34 v1.5, Lemma 8.2 and Appendix A, affine plumbing coordinates. -/
def marked_plumbing_positiveLoop (j : Fin 17) :
    Path marked_plumbing_basepoint marked_plumbing_basepoint := by
  let phase (t : unitInterval) :=
    Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  let q (t : unitInterval) (k : Fin 17) : ℂ := if k = j then phase t else 1
  have hp (t : unitInterval) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hq (t : unitInterval) (k : Fin 17) : ‖q t k‖ = 1 := by
    by_cases h : k = j <;> simp only [q, h, if_true, if_false, hp, norm_one]
  have hm (t : unitInterval) : q t ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro k
    change ‖q t k‖ < (1001 / 1000 : ℝ)
    rw [hq]
    norm_num
  have hn (t : unitInterval) (k : Fin 17) : q t k ≠ 0 := by
    intro h
    have hh := hq t k
    rw [h, norm_zero] at hh
    exact zero_ne_one hh
  have hcont : Continuous q := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · simp only [q, h, if_true]
      dsimp only [phase]
      fun_prop
    · simp only [q, h, if_false]
      exact continuous_const
  refine ⟨⟨fun t ↦ ⟨⟨q t, hm t⟩, hn t⟩, (hcont.subtype_mk _).subtype_mk _⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext k
    change q 0 k = 1
    simp [q, phase]
  · apply Subtype.ext
    apply Subtype.ext
    funext k
    change q 1 k = 1
    simp [q, phase, Complex.exp_two_pi_mul_I]

example (j : Fin 17) (t : unitInterval) :
    ((marked_plumbing_positiveLoop j) t).val.val j =
      Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
  simp only [marked_plumbing_positiveLoop, Path.coe_mk_mk, ContinuousMap.coe_mk, if_true]

end HodgeLean.Foundations.Program.G34Native
