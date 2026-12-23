module

public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # Algebraic spanning in top degree
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Every top-degree rational class is a rational multiple of a point class. -/
theorem algebraicCycleClassSpan_top_eq_top (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    algebraicCycleClassSpan X n = ⊤ := by
  classical
  letI : SmoothOfRelativeDimension n X.hom := by
    rw [← hX]
    infer_instance
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := X.left))
  have hcodim : Order.coheight x = n :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed (f := X.hom) x hx
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  let v : HQ X (2 * n) := cycleComponentSheafClass X x hcodim
  have hv : I v = 1 := hI x hcodim
  have hall : ∀ a : HQ X (2 * n), a ∈ algebraicCycleClassSpan X n := by
    intro a
    have heq : a = I a • v := by
      apply I.injective
      rw [map_smul, hv, smul_eq_mul, mul_one]
    rw [heq]
    apply Submodule.smul_mem
    change cycleComponentSheafClass X x hcodim ∈ algebraicCycleClassSpan X n
    unfold algebraicCycleClassSpan
    apply le_sSup (s := {Submodule.span ℚ {cycleComponentSheafClass X y hy} |
      (y : X.left) (hy : Order.coheight y = n)})
    · exact ⟨x, hcodim, rfl⟩
    · exact Submodule.subset_span (Set.mem_singleton _)
  exact eq_top_iff.mpr (fun a _ => hall a)

end HodgeLean.Foundations.Motives
