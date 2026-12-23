module

public import HodgeLean.Foundations.Motives.CorrespondenceTrace
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange
public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear
public import HodgeLean.Foundations.Library.Curves.CurveDegree

@[expose] public section

/-! # Top-degree cycle realization and degree
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Points of top codimension are closed. -/
theorem isClosed_of_top_coheight (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n : ℕ) (hX : dim X.left = n)
    (x : X.left) (hx : Order.coheight x = n) : IsClosed ({x} : Set X.left) := by
  letI : SmoothOfRelativeDimension n X.hom := by
    rw [← hX]
    infer_instance
  have hh : Order.height x ≤ n - n :=
    SmoothOfRelativeDimension.height_le_sub_of_coheight_eq (f := X.hom) x (p := n) hx
  have hmin : IsMin x := Order.height_eq_zero.mp (by simpa using hh)
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hyx : y ⤳ x := Scheme.le_iff_specializes.mp (hmin (Scheme.le_iff_specializes.mpr hxy))
  exact (hxy.antisymm hyx).eq.symm

/-- On zero-cycles, the normalized trace is the algebraic degree. -/
theorem trace_cycleClass_eq_degree (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_codimCycles X.left ℚ n) :
    trace X n (ccm3_cycleClass X n c) = AlgebraicCycle.degree X.hom c := by
  classical
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  rw [← eq_trace_of_point_normalization X n hX I.toLinearMap hI]
  have hdeg : AlgebraicCycle.degree X.hom c = ∑ᶠ z, c z := by
    rw [AlgebraicCycle.degree_apply]
    apply finsum_congr
    intro z
    by_cases hz : c z = 0
    · simp only [hz, smul_zero]
    · rw [Curves.residueDegree_eq_one (isClosed_of_top_coheight X n hX z (hc z hz)), one_smul]
  have hcoeff : (∑ᶠ z : {z : X.left // Order.coheight z = n}, c z.1) = ∑ᶠ z, c z := by
    rw [finsum_subtype_eq_finsum_cond]
    apply finsum_congr
    intro z
    rw [finsum_eq_if]
    by_cases hz : Order.coheight z = n
    · exact if_pos hz
    · rw [if_neg hz]
      exact (not_ne_iff.mp (fun hn => hz (hc z hn))).symm
  let g : {z : X.left // Order.coheight z = n} → HQ X (2 * n) :=
    fun z => c z.1 • cycleComponentSheafClass X z.1 z.2
  change I (∑ᶠ z, g z) = _
  calc
    I (∑ᶠ z, g z) = ∑ᶠ z, I (g z) := I.toAddEquiv.map_finsum g
    _ = ∑ᶠ z : {z : X.left // Order.coheight z = n}, c z.1 := by
      apply finsum_congr
      intro z
      change I (c z.1 • (cycleComponentSheafClass X z.1 z.2 : HQ X (2 * n))) = c z.1
      calc
        I (c z.1 • (cycleComponentSheafClass X z.1 z.2 : HQ X (2 * n))) =
            c z.1 • I (cycleComponentSheafClass X z.1 z.2) := I.map_smul _ _
        _ = c z.1 * 1 := congrArg (fun r : ℚ => c z.1 * r) (hI z.1 z.2)
        _ = c z.1 := mul_one _
    _ = AlgebraicCycle.degree X.hom c := hcoeff.trans hdeg.symm

/-- Total rational equivalence has zero top-degree realization. -/
theorem cycleClass_ratAll_top_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_ratAll X.left) : ccm3_cycleClass X n c = 0 := by
  have hproj := cycleClass_dimensionProjection X n n hX le_rfl c
  rw [Nat.sub_self] at hproj
  rw [← hproj]
  have hd := dimensionProjection_ratAll X 0 c hc
  have hcodim : dimensionProjection X.left 0 c ∈ a3i_codimCycles X.left ℚ n := by
    intro z hz
    have hh := a2_ratEquivDim_le_dimCycles X ℚ 0 hd z hz
    have hsum := height_add_coheight_eq_dimension X z
    simpa only [hh, Nat.cast_zero, zero_add, hX] using hsum
  apply trace_injective X n hX
  rw [map_zero, trace_cycleClass_eq_degree X n hX _ hcodim]
  exact a2_degree_ratEquiv X ℚ _ hd

/-- Top-degree realization is independent of the total quotient representative. -/
theorem realize_representative_top (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (a : AlgebraicCycle X.left ℚ) :
    realize X n (cycleQuotient X.left a) = ccm3_cycleClass X n a := by
  let d := (cycleQuotient X.left a).out
  have hq : cycleQuotient X.left d = cycleQuotient X.left a := Quotient.out_eq _
  have hr := QuotientAddGroup.eq_iff_sub_mem.mp hq
  have hz := cycleClass_ratAll_top_zero X n hX (d - a) hr
  change cycleClassAddHom X n (d - a) = 0 at hz
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- Top-degree quotient realization has exactly the algebraic component span as range. -/
theorem realize_range_top (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) :
    Set.range (fun a : chowPiece X.left (n : ℤ) => realize X n a.val) =
      {v : HQ X (2 * n) | v ∈ algebraicCycleClassSpan X n} := by
  apply Set.Subset.antisymm
  · exact realize_range_subset X n
  · intro v hv
    obtain ⟨c, hc⟩ := exists_codimCycle_of_mem_span X n v hv
    have hpiece : cycleQuotient X.left c.val ∈ chowPiece X.left (n : ℤ) := by
      simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact AddSubgroup.mem_map.mpr ⟨c.val, c.property, rfl⟩
    exact ⟨⟨cycleQuotient X.left c.val, hpiece⟩,
      (realize_representative_top X n hX c.val).trans hc⟩

end HodgeLean.Foundations.Motives
