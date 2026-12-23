module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffVanishing
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Extending a natural cutoff to integer degrees preserves its vanishing below the cutoff. -/
theorem naturalCochainCutoff_extend_isZero_X {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ)
    (p : ℕ) (n : ℤ) (hn : n < (p : ℤ)) :
    IsZero (((naturalCochainCutoff K p).extend ComplexShape.embeddingUpNat).X n) := by
  let L := naturalCochainCutoff K p
  by_cases hneg : n < 0
  · apply L.isZero_extend_X ComplexShape.embeddingUpNat n
    intro i hi
    change (i : ℤ) = n at hi
    omega
  · have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
      change (n.toNat : ℤ) = n
      omega
    exact (naturalCochainCutoff_isZero_X K p n.toNat (by omega)).of_iso
      (L.extendXIso ComplexShape.embeddingUpNat he)

end HodgeLean.Foundations.Motives
