module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffInclusion
public import Mathlib.Algebra.Homology.Embedding.HomEquiv

@[expose] public section

/-! # Factoring actual cochain maps through a degree cutoff
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A map from a complex vanishing below a cutoff factors into the target's actual stupid cutoff. -/
def naturalCochainCutoffLift {D : Type*} [Category* D]
    [HasZeroMorphisms D] [HasZeroObject D] (K L : CochainComplex D ℕ) (p : ℕ)
    (hK : ∀ i : ℕ, i < p → IsZero (K.X i)) (f : K ⟶ L) :
    K ⟶ naturalCochainCutoff L p := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  refine e.liftExtend (HomologicalComplex.restrictionMap f e) ?_
  intro j hj i hi
  have hip : i < p := by
    by_contra h
    apply ComplexShape.Embedding.BoundaryGE.notMem (e := e) hj hi (i - p)
    change i - p + p = i
    omega
  exact (hK i hip).eq_of_src _ _

end HodgeLean.Foundations.Motives
