module

public import HodgeLean.Foundations.Motives.CorrespondenceKInjectiveComparisonLift
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- An actual comparison map between nonnegative complexes can be chosen with its homotopy before extension. -/
theorem exists_nonnegative_KInjective_comparison_lift
    {C : Type*} [Category* C] [Abelian C]
    {K L I : CochainComplex C ℕ}
    [CochainComplex.IsKInjective (I.extend ComplexShape.embeddingUpNat)]
    (f : K ⟶ L) [QuasiIso f] (u : K ⟶ I) :
    ∃ v : L ⟶ I, Nonempty (Homotopy (f ≫ v) u) := by
  let E := ComplexShape.embeddingUpNat.extendFunctor C
  obtain ⟨v, ⟨h⟩⟩ := exists_KInjective_comparison_lift
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap u ComplexShape.embeddingUpNat)
  let w := E.preimage v
  have hw : E.map w = v := E.map_preimage v
  refine ⟨w, ⟨Homotopy.ofExtend (e := ComplexShape.embeddingUpNat) ?_⟩⟩
  change Homotopy (E.map (f ≫ w)) (E.map u)
  rw [E.map_comp, hw]
  exact h

end HodgeLean.Foundations.Motives
