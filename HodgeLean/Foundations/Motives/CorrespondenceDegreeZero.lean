module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # Rational equivalence in degree zero
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- There are no principal generators in the top dimension. -/
theorem ratEquivDim_top_eq_bot (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) : a2_ratEquivDim X.left ℚ n = ⊥ := by
  apply le_antisymm ?_ bot_le
  change AddSubgroup.closure _ ≤ ⊥
  apply (AddSubgroup.closure_le _).mpr
  rintro c ⟨w, φ, r, hw, hφ, rfl⟩
  have hbound : ((n + 1 : ℕ) : ℕ∞) ≤ n := by
    rw [← hw, ← hX, ← height_add_coheight_eq_dimension X w]
    exact le_add_of_nonneg_right (zero_le : (0 : ℕ∞) ≤ Order.coheight w)
  have hbad : n + 1 ≤ n := by exact_mod_cast hbound
  omega

/-- Total rational equivalence has zero degree-zero realization. -/
theorem cycleClass_ratAll_degree_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_ratAll X.left) : ccm3_cycleClass X 0 c = 0 := by
  have hproj := cycleClass_dimensionProjection X n 0 hX (Nat.zero_le n) c
  rw [Nat.sub_zero] at hproj
  rw [← hproj]
  have hd := dimensionProjection_ratAll X n c hc
  rw [ratEquivDim_top_eq_bot X n hX, AddSubgroup.mem_bot] at hd
  rw [hd]
  exact (cycleClassAddHom X 0).map_zero

/-- Degree-zero realization is independent of the total quotient representative. -/
theorem realize_representative_degree_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (a : AlgebraicCycle X.left ℚ) :
    realize X 0 (cycleQuotient X.left a) = ccm3_cycleClass X 0 a := by
  let d := (cycleQuotient X.left a).out
  have hq : cycleQuotient X.left d = cycleQuotient X.left a := Quotient.out_eq _
  have hr := QuotientAddGroup.eq_iff_sub_mem.mp hq
  have hz := cycleClass_ratAll_degree_zero X n hX (d - a) hr
  change cycleClassAddHom X 0 (d - a) = 0 at hz
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- Degree-zero quotient realization has exactly the algebraic component span as range. -/
theorem realize_range_degree_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    Set.range (fun a : chowPiece X.left (0 : ℤ) => realize X 0 a.val) =
      {v : HQ X 0 | v ∈ algebraicCycleClassSpan X 0} := by
  apply Set.Subset.antisymm
  · exact realize_range_subset X 0
  · intro v hv
    obtain ⟨c, hc⟩ := exists_codimCycle_of_mem_span X 0 v hv
    have hpiece : cycleQuotient X.left c.val ∈ chowPiece X.left (0 : ℤ) := by
      simp only [chowPiece, show (0 : ℤ) ≤ 0 from le_rfl, ↓reduceIte, Int.toNat_zero]
      exact AddSubgroup.mem_map.mpr ⟨c.val, c.property, rfl⟩
    exact ⟨⟨cycleQuotient X.left c.val, hpiece⟩,
      (realize_representative_degree_zero X (dim X.left) rfl c.val).trans hc⟩

end HodgeLean.Foundations.Motives
