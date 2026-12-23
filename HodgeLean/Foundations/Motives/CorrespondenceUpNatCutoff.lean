module

public import Mathlib.Algebra.Homology.Embedding.Basic

@[expose] public section

/-! # Natural-degree cutoff embeddings
-/
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Translation by a natural cutoff preserves and reflects the cochain relation. -/
instance deRhamUpNatCutoffIsRelIff (p : ℕ) :
    (ComplexShape.embeddingUp'Add (1 : ℕ) p).IsRelIff := by
  dsimp [ComplexShape.embeddingUp'Add]
  infer_instance

/-- Every degree above a natural cutoff remains above it after the cochain differential. -/
instance deRhamUpNatCutoffIsTruncGE (p : ℕ) :
    (ComplexShape.embeddingUp'Add (1 : ℕ) p).IsTruncGE where
  toIsRelIff := deRhamUpNatCutoffIsRelIff p
  mem_next {j k} h := by
    refine ⟨j + 1, ?_⟩
    change j + p + 1 = k at h
    change (j + 1) + p = k
    omega

end HodgeLean.Foundations.Motives
