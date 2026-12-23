module
-- shake: keep-all

public import HodgeLean.Foundations.ProductQuotientCoverProofs

/-! Implication from a quotient covering to its product with the identity on a
parameter space carrying the trivial deck action. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.ProductQuotientCover

/-- The product projection is a quotient covering with deck transformations on the
second factor.
Source: Mathlib `IsQuotientCoveringMap` and the product topology. -/
theorem isQuotientCoveringMap_id_prodMap
    {B E X G : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E]
    {p : E → X} (hp : IsQuotientCoveringMap p G) :
    letI : MulAction G B :=
      { smul := fun _ b ↦ b
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    IsQuotientCoveringMap (Prod.map (id : B → B) p) G :=
  isQuotientCoveringMap_id_prodMap_aux hp

example {B E X G : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E]
    {p : E → X} (hp : IsQuotientCoveringMap p G) :
    IsCoveringMap (Prod.map (id : B → B) p) := by
  letI : MulAction G B :=
    { smul := fun _ b ↦ b
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  exact (isQuotientCoveringMap_id_prodMap (B := B) hp).isCoveringMap

end HodgeLean.Foundations.ProductQuotientCover
