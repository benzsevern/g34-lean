module

public import HodgeLean.Foundations.Motives.CorrespondenceChartNormalSupportPair
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization

@[expose] public section

/-! # The actual relative prime representative in its original normal coordinates
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual normalized prime representative becomes the original
normal-coordinate coclass under the literal chart support-pair isomorphism.
Source: Fulton, Intersection Theory, §19.1; Borel--Haefliger (1961), §2. -/
theorem normalized_prime_normal_coclass_representative (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (z : X.left) (hz : Order.coheight z = p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))ᶜ) (2 * p))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)) p β)
    (x : ComplexPoint X) (hx : x ∈ cycleComponentSmoothSupportAmbientOpen X z)
    (hxS : x ∈ cycleComponentSupport X z) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - p) → ℂ) × (Fin p → ℂ)))
      (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom
        (Function.locallyFinsuppWithin.single z (1 : ℚ)) ↔ (e y).2 = 0),
      x ∈ e.source ∧ a3b4_IsHolChart X.hom e ∧
      ∃ (U : Set (ComplexPoint X)) (hUe : U ⊆ e.source), IsOpen U ∧ x ∈ U ∧
        relativeCohomologyMap ℚ (2 * p)
          (a3b4_neighborhoodPairMap U
            (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))) β =
          chartNormalProjectionCoclass (Fin (dim X.left - p) → ℂ) p e
            (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))) hS U hUe := by
  obtain ⟨e, heS, hxe, hehol, _⟩ := component_class_holomorphic_normal_chart X p z hz x hx hxS
  have hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom
      (Function.locallyFinsuppWithin.single z (1 : ℚ)) ↔ (e y).2 = 0 := by
    intro y hy
    rw [prime_cycle_analytic_support]
    exact heS y hy
  have hxβ : x ∈ a3b4_cycleSupport X.hom
      (Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
    rw [prime_cycle_analytic_support]
    exact hxS
  obtain ⟨U, hUe, hU, hxU, hloc⟩ := hβ (dim X.left - p) e hS x hxe hxβ hehol
  rw [prime_cycle_analytic_multiplicity X z x hxS, one_smul] at hloc
  exact ⟨e, hS, hxe, hehol, U, hUe, hU, hxU, hloc⟩

end HodgeLean.Foundations.Motives
