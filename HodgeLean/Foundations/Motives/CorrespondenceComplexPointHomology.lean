module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantProper

@[expose] public section

/-! # Positive singular homology of the actual complex point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every positive-degree singular homology class of the actual complex
point vanishes, through the original field cohomology comparison and evaluation.
Source: Hatcher, Algebraic Topology, §§2.1, 3.1. -/
theorem complex_point_homology_eq_zero (k : ℕ) (hk : 0 < k)
    (c : Homology ℚ (TopCat.of (ComplexPoint ccm16_point)) k) : c = 0 := by
  letI : SmoothOfRelativeDimension 0 ccm16_point.hom := by
    change SmoothOfRelativeDimension 0 (𝟙 (Spec ↧ℂ))
    infer_instance
  letI : Subsingleton (HQ ccm16_point k) :=
    j5d_subsingleton_HQ_of_lt ccm16_point 0 (by omega)
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  obtain ⟨a, rfl⟩ := ((cupComparison ccm16_point k).trans
    (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint ccm16_point)) k)).surjective l
  change cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint ccm16_point)) k
    (cupComparison ccm16_point k a) c = 0
  rw [Subsingleton.elim a 0, map_zero, map_zero, LinearMap.zero_apply]

/-- An actual constant continuous map annihilates every positive-degree
rational singular homology class, through the actual complex point.
Source: Hatcher, Algebraic Topology, §2.1, functoriality. -/
theorem homologyMap_eq_zero_of_constant {X Y : TopCat.{0}}
    (f : X ⟶ Y) (y : Y) (hf : ∀ x, f x = y)
    (k : ℕ) (hk : 0 < k) (c : Homology ℚ X k) :
    homologyMap ℚ k f c = 0 := by
  let o : ComplexPoint ccm16_point := 𝟙 ccm16_point
  let t : X ⟶ TopCat.of (ComplexPoint ccm16_point) :=
    TopCat.ofHom ⟨fun _ => o, continuous_const⟩
  let s : TopCat.of (ComplexPoint ccm16_point) ⟶ Y :=
    TopCat.ofHom ⟨fun _ => y, continuous_const⟩
  have he : f = t ≫ s := by
    ext x
    exact hf x
  rw [he, homologyMap_comp, LinearMap.comp_apply,
    complex_point_homology_eq_zero k hk (homologyMap ℚ k t c), map_zero]

#print axioms homologyMap_eq_zero_of_constant
#print axioms complex_point_homology_eq_zero
end HodgeLean.Foundations.Motives
