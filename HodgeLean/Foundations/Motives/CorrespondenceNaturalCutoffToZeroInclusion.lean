module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffToZero

@[expose] public section

/-! # Inclusion compatibility for maps to the zero cutoff
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The canonical map to the zero cutoff preserves the actual inclusion into the full complex. -/
theorem naturalCochainCutoffToZero_inclusion {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) (p : ℕ) :
    naturalCochainCutoffToZero K p ≫ naturalCochainCutoffInclusion K 0 =
      naturalCochainCutoffInclusion K p := by
  letI := naturalCochainCutoffInclusion_zero_isIso K
  change (naturalCochainCutoffInclusion K p ≫ inv (naturalCochainCutoffInclusion K 0)) ≫
    naturalCochainCutoffInclusion K 0 = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeLean.Foundations.Motives
