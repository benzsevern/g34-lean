module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDerivativeDecay
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! # Differentiating a translated exponential period frame -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

/-- Coordinate motion in the logarithmic covering, based at `u`.
Source: G34 v1.5, Proposition 8.5, `∂/∂zⱼ = 2πi uⱼ ∂/∂uⱼ`. -/
def boundary_logMotion (a : ℂ) (u : Fin n → ℂ) (j : Fin n) (s : ℂ) : Fin n → ℂ :=
  u + (Complex.exp (a * s) - 1) • Pi.single j (u j)

/-- The coordinate motion has the required logarithmic velocity.
Source: G34 v1.5, Proposition 8.5. -/
theorem boundary_logMotion_derivative (a : ℂ) (u : Fin n → ℂ) (j : Fin n) :
    HasDerivAt (boundary_logMotion a u j) (a • Pi.single j (u j)) 0 := by
  have he := ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
  have h := (hasDerivAt_const (0 : ℂ) u).add
    ((he.sub_const 1).smul_const (Pi.single j (u j)))
  convert! h using 1 <;> simp [boundary_logMotion]

/-- C2: undoing the exponential translation gives the full derivative in
each logarithmic direction. The theorem is valid for every finite number
of parameters and for arbitrary endomorphisms, before any rank argument.
Source: G34 v1.5, Proposition 8.5; Schmid (4.12). -/
theorem boundary_translated_frame_derivative (ψ : (Fin n → ℂ) → E)
    (u : Fin n → ℂ) (hψ : DifferentiableAt ℂ ψ u)
    (M : E →L[ℂ] E) (a : ℂ) (j : Fin n) :
    HasDerivAt (fun s : ℂ ↦ (NormedSpace.exp (s • M))
      (ψ (boundary_logMotion a u j s)))
      (M (ψ u) + (a * u j) • fderiv ℂ ψ u (Pi.single j 1)) 0 := by
  have hm : boundary_logMotion a u j 0 = u := by
    simp only [boundary_logMotion, mul_zero, Complex.exp_zero, sub_self, zero_smul, add_zero]
  have hp := (show HasFDerivAt ψ (fderiv ℂ ψ u) (boundary_logMotion a u j 0) by
    simpa only [hm] using hψ.hasFDerivAt).comp_hasDerivAt (0 : ℂ)
      (boundary_logMotion_derivative a u j)
  have he := hasDerivAt_exp_smul_const M (0 : ℂ)
  have h := he.clm_apply hp
  have hs : Pi.single j (u j) = (u j) • (Pi.single j (1 : ℂ)) := by
    ext k
    by_cases hk : j = k
    · subst k; simp
    · simp [Pi.single_apply, hk, Ne.symm hk]
  simpa only [Function.comp_def, hm, zero_smul, NormedSpace.exp_zero, one_mul,
    one_apply_eq_self, hs, map_smul, smul_smul] using h

#print axioms boundary_logMotion_derivative
#print axioms boundary_translated_frame_derivative
end HodgeLean.Foundations.Program
