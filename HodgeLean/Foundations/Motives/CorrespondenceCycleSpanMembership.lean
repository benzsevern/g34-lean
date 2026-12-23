module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs

@[expose] public section

/-! # The range of cycle realization before passage to the quotient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every cycle realizes inside the span of component classes. -/
theorem cycleClass_mem_span (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (c : AlgebraicCycle X.left ℚ) :
    ccm3_cycleClass X p c ∈ algebraicCycleClassSpan X p := by
  classical
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let g : {z : X.left // Order.coheight z = p} → HQ X (2 * p) :=
    fun z => c z.1 • cycleComponentSheafClass X z.1 z.2
  have hfin : (Function.support g).Finite := by
    apply (c.finite_support.preimage (Set.injOn_of_injective Subtype.val_injective)).subset
    intro z hz hcz
    exact hz (by simp only [g, hcz, zero_smul])
  unfold ccm3_cycleClass
  rw [finsum_eq_sum_of_support_subset g (s := hfin.toFinset) (by
    intro z hz
    exact hfin.mem_toFinset.mpr hz)]
  apply Submodule.sum_mem
  intro z hz
  apply Submodule.smul_mem
  unfold algebraicCycleClassSpan
  apply le_sSup (s := {Submodule.span ℚ {cycleComponentSheafClass X y hy} |
    (y : X.left) (hy : Order.coheight y = p)})
  · exact ⟨z.1, z.2, rfl⟩
  · exact Submodule.subset_span (Set.mem_singleton _)

/-- Quotient representative realization always takes values in the component span. -/
theorem realize_mem_span (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (a : a3i_ChowTotal X.left) :
    realize X p a ∈ algebraicCycleClassSpan X p :=
  cycleClass_mem_span X p a.out

/-- The forward inclusion of the graded realization range. -/
theorem realize_range_subset (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ) :
    Set.range (fun a : chowPiece X.left (p : ℤ) => realize X p a.val) ⊆
      {v : HQ X (2 * p) | v ∈ algebraicCycleClassSpan X p} := by
  rintro v ⟨a, rfl⟩
  exact realize_mem_span X p a.val


end HodgeLean.Foundations.Motives
