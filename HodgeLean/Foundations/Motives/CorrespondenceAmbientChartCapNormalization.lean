module

public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCap
public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapNormalCoclass

@[expose] public section

/-! # Original ambient chart cap of an actually normalized restriction
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual ambient restriction equal to the original normal coclass caps
to the original tangential complex local class.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem ambientChartCanonicalCapLinear_normalized (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) Sᶜ) (2 * p))
    (he : a3b4_IsHolChart X.hom e)
    (hβ : relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap U S) β =
      chartNormalProjectionCoclass (Fin r → ℂ) p e S hS U hUe) :
    ambientChartCanonicalCapLinear X p r hX e x hx hx0 S hS U hUe hU hxU β =
      standardComplexLocalClass ℚ r := by
  change chartCanonicalNormalCapLinear X p r hX e x hx hx0 S hS U hUe hU hxU
    (relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap U S) β) = _
  rw [hβ]
  exact chartCanonicalNormalCapLinear_normalCoclass X p r hX e x hx hx0 S hS U hUe hU hxU he

end HodgeLean.Foundations.Motives
