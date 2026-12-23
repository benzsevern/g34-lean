module

public import HodgeLean.Foundations.Motives.CorrespondenceUpNatCutoff
public import HodgeConjecture.Mathlib.Algebra.Homology.StupidTruncation

@[expose] public section

/-! # Natural-degree stupid cutoffs of cochain complexes
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A cochain complex with all natural degrees below a chosen cutoff removed. -/
def naturalCochainCutoff {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (K : CochainComplex D ℕ) (p : ℕ) : CochainComplex D ℕ := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  exact K.stupidTrunc e

end HodgeLean.Foundations.Motives
