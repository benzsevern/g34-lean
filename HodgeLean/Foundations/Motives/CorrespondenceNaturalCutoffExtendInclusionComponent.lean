module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffInclusionComponent
public import Mathlib.Algebra.Homology.Embedding.Extend

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Extension preserves the retained-degree isomorphisms of the actual natural cutoff inclusion. -/
theorem naturalCochainCutoffInclusion_extend_f_isIso {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ)
    (p : ℕ) (n : ℤ) (hn : (p : ℤ) ≤ n) :
    IsIso ((HomologicalComplex.extendMap (naturalCochainCutoffInclusion K p)
      ComplexShape.embeddingUpNat).f n) := by
  have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
    change (n.toNat : ℤ) = n
    omega
  rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat he]
  letI := naturalCochainCutoffInclusion_f_isIso K p n.toNat (by omega)
  infer_instance

end HodgeLean.Foundations.Motives
