module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeNormalCoclassRepresentative
public import HodgeLean.Foundations.Motives.CorrespondenceFlattenedNormalCoclassRefinement
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCapNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapNormalCoclass
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PrescribedChart

@[expose] public section

/-! # Original prime normalization on actual flattened chart-cap tests
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- Every actual normalized prime representative has an actual flattened
normal-chart test with cap value the original tangential complex orientation.
Source: Fulton, Intersection Theory, §19.1; Borel--Haefliger (1961), §2. -/
theorem normalized_prime_flattened_chart_cap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r) (z : X.left) (hz : Order.coheight z = p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))ᶜ) (2 * p))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)) p β)
    (x : ComplexPoint X) (hx : x ∈ cycleComponentSmoothSupportAmbientOpen X z)
    (hxS : x ∈ cycleComponentSupport X z) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
      (hxe : x ∈ e.source)
      (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom
        (Function.locallyFinsuppWithin.single z (1 : ℚ)) ↔ (e y).2 = 0),
      a3b4_IsHolChart X.hom e ∧
      let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hxe
      ambientChartCanonicalCapLinear X p r hX e x hxe
        ((hS x hxe).mp ((prime_cycle_analytic_support X z).symm ▸ hxS))
        (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))) hS W
        (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hxe) W.isOpen
        (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hxe) β =
          standardComplexLocalClass ℚ r := by
  have hr : dim X.left - p = r := by omega
  have hrep := normalized_prime_normal_coclass_representative X p z hz β hβ x hx hxS
  rw [hr] at hrep
  obtain ⟨e, hS, hxe, he, U, hUe, hU, hxU, hloc⟩ := hrep
  let S := a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))
  have hxβ : x ∈ S := by
    change x ∈ a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))
    rw [prime_cycle_analytic_support]
    exact hxS
  let e' := e.restrOpen U hU
  have hx' : x ∈ e'.source := ⟨hxe, hxU⟩
  have hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0 := fun y hy => hS y hy.1
  have he' : a3b4_IsHolChart X.hom e' := a3b4g_isHolChart_restrOpen e he U hU
  let W := flattenedSupportNeighborhood (Fin r → ℂ) p e' x hx'
  let hWe' := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e' x hx'
  have hWloc' := normal_coclass_flattened_refinement r p e S hS x hxe β U hUe hU hxU hloc
  refine ⟨e', hx', hS', he', ?_⟩
  exact ambientChartCanonicalCapLinear_normalized X p r hX e' x hx' _ S hS' W hWe' W.isOpen
    (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e' x hx') β he' hWloc'

end HodgeLean.Foundations.Motives
