module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoff
public import HodgeLean.Foundations.Motives.CorrespondenceUpNatCutoff

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual natural-degree cutoff vanishes in every degree below its bound. -/
theorem naturalCochainCutoff_isZero_X {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ)
    (p i : ℕ) (hi : i < p) : IsZero ((naturalCochainCutoff K p).X i) := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  apply K.isZero_stupidTrunc_X e i
  intro j hj
  change j + p = i at hj
  omega

end HodgeLean.Foundations.Motives
