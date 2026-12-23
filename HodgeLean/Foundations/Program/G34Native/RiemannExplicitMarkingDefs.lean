module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoTransport

/-! # Slit geometry for presentations in prescribed sphere coordinates -/

@[expose] public section

noncomputable section
open Manifold Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

/-- The finite points below or off every upward vertical slit from a branch value.
Source: `RiemannRochTop_positive_basis_outer_relation`, the basepoint and stem conditions. -/
def upperSlitComplement (A : Set ℂ) : Set (OnePoint ℂ) :=
  {w | ∃ z : ℂ, w = (z : OnePoint ℂ) ∧
    ∀ a ∈ A, z.re = a.re → z.im < a.im}

example (z : ℂ) : (z : OnePoint ℂ) ∈ upperSlitComplement ∅ :=
  ⟨z, rfl, fun _ ha => False.elim ha⟩

example :
    ((-Complex.I : ℂ) : OnePoint ℂ) ∈ upperSlitComplement {0} ∧
    (Complex.I : OnePoint ℂ) ∉ upperSlitComplement {0} := by
  constructor
  · refine ⟨-Complex.I, rfl, ?_⟩
    intro a ha _
    have ha₀ : a = 0 := ha
    subst a
    simpa only [Complex.neg_im, Complex.I_im, Complex.zero_im] using
      (neg_lt_zero.mpr Real.zero_lt_one)
  · rintro ⟨z, hz, hslit⟩
    have h : Complex.I = z := OnePoint.coe_injective hz
    subst z
    have him := hslit 0 (Set.mem_singleton _) (by simp only [Complex.I_re, Complex.zero_re])
    exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1))
      (by simpa only [Complex.I_im, Complex.zero_im] using him)

end HodgeLean.Foundations.Program.G34Native
