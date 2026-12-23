module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapLinear
public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapNormalization

@[expose] public section

/-! # Exact chart-cap value of the original normal coclass
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual chart-cap linear map sends the original normal coclass to the
original tangential complex orientation, with coefficient one.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem chartCanonicalNormalCapLinear_normalCoclass (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source) (hU : IsOpen U) (hxU : x ∈ U)
    (he : a3b4_IsHolChart X.hom e) :
    chartCanonicalNormalCapLinear X p r hX e x hx hx0 S hS U hUe hU hxU
      (chartNormalProjectionCoclass (Fin r → ℂ) p e S hS U hUe) =
        standardComplexLocalClass ℚ r := by
  change chartCanonicalNormalCap X p r hX e x hx hx0 S hS U hUe hU hxU _ = _
  apply chartCanonicalNormalCap_of_normal_coordinates X p r hX e he x hx hx0 S hS U hUe hU hxU
  rw [← chartNormalSupportPairIso_coclass, ← LinearMap.comp_apply,
    ← relativeCohomologyMap_comp, Iso.inv_hom_id, relativeCohomologyMap_id, LinearMap.id_apply]

end HodgeLean.Foundations.Motives
