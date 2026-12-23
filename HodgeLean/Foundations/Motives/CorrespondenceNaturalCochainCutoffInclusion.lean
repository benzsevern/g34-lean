module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoff

@[expose] public section

/-! # Inclusion of natural cochain cutoffs
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual inclusion of a natural-degree stupid cutoff into its original complex. -/
def naturalCochainCutoffInclusion {D : Type*} [Category* D]
    [HasZeroMorphisms D] [HasZeroObject D] (K : CochainComplex D ℕ) (p : ℕ) :
    naturalCochainCutoff K p ⟶ K := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsTruncGE := deRhamUpNatCutoffIsTruncGE p
  exact HomologicalComplex.stupidTruncInclusion K e

end HodgeLean.Foundations.Motives
