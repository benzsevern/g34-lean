module

public import HodgeConjecture.Mathlib.Algebra.Homology.StupidTruncation
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The literal integer cutoff inclusion is an isomorphism in every retained degree. -/
theorem integerCochainCutoffInclusion_f_isIso {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ)
    (p n : ℤ) (hn : p ≤ n) :
    IsIso ((HomologicalComplex.stupidTruncInclusion K (ComplexShape.embeddingUpIntGE p)).f n) := by
  have h : (ComplexShape.embeddingUpIntGE p).f (n - p).toNat = n := by
    change p + ((n - p).toNat : ℤ) = n
    omega
  rw [HomologicalComplex.stupidTruncInclusion_f K (ComplexShape.embeddingUpIntGE p) h]
  infer_instance

end HodgeLean.Foundations.Motives
