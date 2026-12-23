module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffZeroInclusion

@[expose] public section

/-! # Canonical maps to the degree-zero natural cutoff
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Map a natural cutoff to the zero cutoff through their actual inclusions into the original complex. -/
def naturalCochainCutoffToZero {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) (p : ℕ) :
    naturalCochainCutoff K p ⟶ naturalCochainCutoff K 0 := by
  letI := naturalCochainCutoffInclusion_zero_isIso K
  exact naturalCochainCutoffInclusion K p ≫ inv (naturalCochainCutoffInclusion K 0)

end HodgeLean.Foundations.Motives
