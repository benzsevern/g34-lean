module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffInclusionComponent

@[expose] public section

/-! # The degree-zero natural cutoff
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The zero cutoff retains the entire natural cochain complex. -/
theorem naturalCochainCutoffInclusion_zero_isIso {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) :
    IsIso (naturalCochainCutoffInclusion K 0) := by
  letI : ∀ n, IsIso ((naturalCochainCutoffInclusion K 0).f n) :=
    fun n => naturalCochainCutoffInclusion_f_isIso K 0 n (Nat.zero_le n)
  exact HomologicalComplex.Hom.isIso_of_components _

end HodgeLean.Foundations.Motives
