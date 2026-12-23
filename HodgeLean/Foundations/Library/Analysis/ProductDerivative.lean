module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! # Recovering a total derivative from its two coordinate restrictions -/
noncomputable section
namespace HodgeLean.Foundations.Library
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For a differentiable map, the scalar direction and the remaining
coordinate directions determine the full derivative. -/
theorem hasFDerivAt_of_scalar_partials
    (f : 𝕜 × E → F) (x : E) (A : F) (B : E →L[𝕜] F)
    (hf : DifferentiableAt 𝕜 f (0, x))
    (hA : HasDerivAt (fun z ↦ f (z, x)) A 0)
    (hB : HasFDerivAt (fun y ↦ f (0, y)) B x) :
    HasFDerivAt f ((ContinuousLinearMap.fst 𝕜 𝕜 E).smulRight A +
      B.comp (ContinuousLinearMap.snd 𝕜 𝕜 E)) (0, x) := by
  let D := fderiv 𝕜 f (0, x)
  have hfirst : D (1, 0) = A := by
    have h := hf.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : 𝕜)).prodMk (hasDerivAt_const (0 : 𝕜) x))
    exact h.unique hA
  have hsecond : D.comp (ContinuousLinearMap.inr 𝕜 𝕜 E) = B := by
    have h := hf.hasFDerivAt.comp x
      ((hasFDerivAt_const (0 : 𝕜) x).prodMk (hasFDerivAt_id x))
    exact h.unique hB
  have heq : D = (ContinuousLinearMap.fst 𝕜 𝕜 E).smulRight A +
      B.comp (ContinuousLinearMap.snd 𝕜 𝕜 E) := by
    apply ContinuousLinearMap.ext
    rintro ⟨z, y⟩
    have hz : D (z, 0) = z • A := by
      have h := D.map_smul z (1, 0)
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, hfirst] using h
    have hy : D (0, y) = B y := congrArg (fun L : E →L[𝕜] F ↦ L y) hsecond
    have hsum := D.map_add (z, 0) (0, y)
    simpa only [Prod.mk_add_mk, add_zero, zero_add, hz, hy,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd'] using hsum
  rw [← heq]
  exact hf.hasFDerivAt

#print axioms hasFDerivAt_of_scalar_partials
end HodgeLean.Foundations.Library
