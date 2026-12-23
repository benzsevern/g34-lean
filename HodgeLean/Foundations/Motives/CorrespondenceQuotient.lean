module

public import HodgeLean.Foundations.Motives.CorrespondenceGrading

@[expose] public section

/-! # The graded cycle quotient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Graded prerequisite `graded_quotient_comparison` for correspondence actions and composition.
Source: Fulton, Intersection Theory, second edition, §§1.3, 8.3. -/
theorem gradedQuotientComparison (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    ∃ e : ((a3i_codimCycles X.left ℚ p) ⧸
      (a2_ratEquivDim X.left ℚ (n - p)).comap (a3i_codimCycles X.left ℚ p).subtype) ≃+
        chowPiece X.left (p : ℤ),
      ∀ c : a3i_codimCycles X.left ℚ p,
        (e (QuotientAddGroup.mk c)).val = cycleQuotient X.left c.val := by
  classical
  let C := a3i_codimCycles X.left ℚ p
  let f : C →+ chowPiece X.left (p : ℤ) := {
    toFun := fun c => ⟨cycleQuotient X.left c.val, by
      change cycleQuotient X.left c.val ∈ chowPiece X.left (p : ℤ)
      simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact AddSubgroup.mem_map.mpr ⟨c.val, c.property, rfl⟩⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hf : Function.Surjective f := by
    intro a
    have ha := a.property
    simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
    obtain ⟨c, hc, he⟩ := AddSubgroup.mem_map.mp ha
    exact ⟨⟨c, hc⟩, Subtype.ext he⟩
  have hker : (a2_ratEquivDim X.left ℚ (n - p)).comap C.subtype = f.ker := by
    ext c
    change c.val ∈ a2_ratEquivDim X.left ℚ (n - p) ↔ f c = 0
    rw [← ratAll_on_codimension X n p hX hp c.val c.property]
    change c.val ∈ a3i_ratAll X.left ↔ f c = 0
    rw [← QuotientAddGroup.eq_zero_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
  refine ⟨e, fun c => ?_⟩
  rfl


end HodgeLean.Foundations.Motives
