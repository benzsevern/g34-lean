module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductInduction
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAbsoluteSlantCup
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAbsoluteSlantOtherCup
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceOtherCup

@[expose] public section

/-! # Canonical absolute slant equals the original singular product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Slant with the original canonical top cycle is the original Kunneth trace,
including all first-factor degrees and an arbitrary second space. -/
theorem canonicalAbsoluteProductSlantPositive_eq_singularProductTrace
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (q : ℕ)
    (hfinite : ∀ i : ℕ, Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (ComplexPoint X)) i))
    (c : Cohomology ℚ (TopCat.of (ComplexPoint X × Y)) (2 * n + (q + 1))) :
    canonicalAbsoluteProductSlantPositive X n hX hn Y q c =
      singularProductTrace (TopCat.of (ComplexPoint X)) Y hfinite (2 * n) (q + 1)
        ((trace X n).comp (cupComparison X (2 * n)).symm.toLinearMap) c := by
  apply singularProductCohomology_induction (TopCat.of (ComplexPoint X)) Y hfinite
    (2 * n + (q + 1)) (fun c =>
      canonicalAbsoluteProductSlantPositive X n hX hn Y q c =
        singularProductTrace (TopCat.of (ComplexPoint X)) Y hfinite (2 * n) (q + 1)
          ((trace X n).comp (cupComparison X (2 * n)).symm.toLinearMap) c)
  · rw [map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro r s hrs a b
    by_cases hr : r = 2 * n
    · subst r
      have hs : s = q + 1 := by omega
      subst s
      obtain ⟨a, rfl⟩ := (cupComparison X (2 * n)).surjective a
      rw [canonicalAbsoluteProductSlantPositive_projection_cup,
        singularProductTrace_projection_cup]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    · rw [canonicalAbsoluteProductSlantPositive_projection_cup_other X n hX hn Y q r s hrs hr,
        singularProductTrace_projection_cup_other_degree _ Y hfinite (2 * n) (q + 1)
          r s _ hrs hr]

end HodgeLean.Foundations.Motives
