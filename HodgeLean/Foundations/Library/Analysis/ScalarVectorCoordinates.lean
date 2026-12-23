module

public import HodgeLean.Foundations.Library.Analysis.ProductDerivative

@[expose] public section

/-! # Transport of a scalar and vector derivative through fixed coordinates -/
noncomputable section
namespace HodgeLean.Foundations.Library
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A fixed vector coordinate equivalence preserves the scalar parameter and
carries its derivative column through that same equivalence. -/
theorem HasFDerivAt.scalarVectorCoordinates
    (b : E ≃L[𝕜] F) {f : 𝕜 × E → E} {x A : E}
    (hf : HasFDerivAt f
      ((ContinuousLinearMap.fst 𝕜 𝕜 E).smulRight A +
        ContinuousLinearMap.snd 𝕜 𝕜 E) (0, x)) :
    HasFDerivAt (fun z : 𝕜 × F ↦ b (f (z.1, b.symm z.2)))
      ((ContinuousLinearMap.fst 𝕜 𝕜 F).smulRight (b A) +
        ContinuousLinearMap.snd 𝕜 𝕜 F) (0, b x) := by
  let L : 𝕜 × F →L[𝕜] 𝕜 × E :=
    (ContinuousLinearMap.fst 𝕜 𝕜 F).prod
      (b.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜 𝕜 F))
  have hL : L (0, b x) = (0, x) := by simp [L]
  have hf' : HasFDerivAt f
      ((ContinuousLinearMap.fst 𝕜 𝕜 E).smulRight A +
        ContinuousLinearMap.snd 𝕜 𝕜 E) (L (0, b x)) := by
    rw [hL]
    exact hf
  have h := b.toContinuousLinearMap.hasFDerivAt.comp (0, b x)
    (hf'.comp (0, b x) L.hasFDerivAt)
  have hD : b.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst 𝕜 𝕜 E).smulRight A +
        ContinuousLinearMap.snd 𝕜 𝕜 E).comp L) =
      (ContinuousLinearMap.fst 𝕜 𝕜 F).smulRight (b A) +
        ContinuousLinearMap.snd 𝕜 𝕜 F := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, y⟩
    simp [L, ContinuousLinearMap.comp_apply]
  rw [hD] at h
  exact h

#print axioms HasFDerivAt.scalarVectorCoordinates
end HodgeLean.Foundations.Library
