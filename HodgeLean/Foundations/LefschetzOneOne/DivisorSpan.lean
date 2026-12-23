module

public import HodgeLean.Foundations.LefschetzOneOne.Defs

@[expose] public section

/-! # Algebraicity of rational divisor classes -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.LefschetzOneOne

theorem cycleClass_mem_algebraicCycleClassSpan (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (c : AlgebraicCycle X.left ℚ) :
    ccm3_cycleClass X q c ∈ algebraicCycleClassSpan X q := by
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let g : {z : X.left // Order.coheight z = q} → HQ X (2 * q) :=
    fun z ↦ c z.1 • cycleComponentSheafClass X z.1 z.2
  have hfin : (Function.support g).Finite := by
    apply (c.finite_support.preimage (Set.injOn_of_injective Subtype.val_injective)).subset
    intro z hz
    intro hcz
    apply hz
    simp only [g, hcz, zero_smul]
    rfl
  unfold ccm3_cycleClass
  rw [finsum_eq_sum_of_support_subset g (s := hfin.toFinset) (by
    intro z hz
    exact hfin.mem_toFinset.mpr hz)]
  apply Submodule.sum_mem
  intro z hz
  apply Submodule.smul_mem
  unfold algebraicCycleClassSpan
  apply le_sSup (s := {Submodule.span ℚ {cycleComponentSheafClass X y hy} |
    (y : X.left) (hy : Order.coheight y = q)})
  exact ⟨z.1, z.2, rfl⟩
  exact Submodule.subset_span (Set.mem_singleton _)


#print axioms cycleClass_mem_algebraicCycleClassSpan
end HodgeLean.Foundations.LefschetzOneOne
