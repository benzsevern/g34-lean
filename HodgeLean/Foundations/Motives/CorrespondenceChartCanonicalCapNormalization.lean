module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCap

@[expose] public section

/-! # Canonical cap of the actual normalized chart representative
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual relative representative, identified by its literal chart
support isomorphism, caps to exactly the complementary complex local class.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem chartCanonicalNormalCap_of_normal_coordinates (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (he : a3b4_IsHolChart X.hom e)
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    (α : RelativeCohomology ℚ (neighborhoodSupportComplementPair U S) (2 * p))
    (hα : relativeCohomologyMap ℚ (2 * p) (chartNormalSupportPairIso e S hS U hUe).inv α =
      ccm17_normalClass (TopCat.of U) p (chartNormalCoordinateMap e U hUe)) :
    chartCanonicalNormalCap X p r hX e x hx hx0 S hS U hUe hU hxU α =
      standardComplexLocalClass ℚ r := by
  letI : SmoothOfRelativeDimension (p + r) X.hom := by rw [← hX]; infer_instance
  let E := centeredNormalChart e x
  have hxE : x ∈ E.source := ⟨⟨hx, by trivial⟩, by trivial⟩
  have hUE : U ⊆ E.source := fun _ hy => ⟨⟨hUe hy, by trivial⟩, by trivial⟩
  have he0 : E x = 0 := sub_self _
  have hzero : ∀ y : U, chartNormalCoordinateMap e U hUe y = 0 →
      chartCenteredTangentialCoordinateMap e x U hUe y = 0 → y.val = x := by
    intro y hf hg
    apply e.injOn (hUe y.property) hx
    apply Prod.ext
    · exact sub_eq_zero.mp hg
    · exact hf.trans hx0.symm
  unfold chartCanonicalNormalCap
  rw [hα]
  exact canonicalTopCycle_normal_cap_projection X p r hX E
    (centeredNormalChart_contMDiffOn X (p + r) r p e he x) x hxE he0
    U hU hxU hUE (chartNormalCoordinateMap e U hUe)
    (chartCenteredTangentialCoordinateMap e x U hUe)
    (centeredNormalChart_coordinates e x hx0 U hUe) hzero

end HodgeLean.Foundations.Motives
