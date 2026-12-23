module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCap

@[expose] public section

/-! # Linearity of the original chart-normal cap map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original chart-normal cap, bundled as its actual rational linear map.
Source: Hatcher, Algebraic Topology, §3.3, bilinearity of relative cap. -/
def chartCanonicalNormalCapLinear (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    : RelativeCohomology ℚ (neighborhoodSupportComplementPair U S) (2 * p) →ₗ[ℚ]
      RelativeHomology ℚ (puncturedPair ℂ r) (2 * r) where
  toFun := chartCanonicalNormalCap X p r hX e x hx hx0 S hS U hUe hU hxU
  map_add' α β := by
    dsimp only [chartCanonicalNormalCap]
    simp only [map_add, LinearMap.add_apply]
  map_smul' a α := by
    dsimp only [chartCanonicalNormalCap]
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

end HodgeLean.Foundations.Motives
