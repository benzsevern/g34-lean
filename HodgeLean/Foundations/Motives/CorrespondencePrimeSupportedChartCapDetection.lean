module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedChartCapDetection
public import HodgeLean.Adapters.NormalConeB4aClassBoundary

@[expose] public section

/-! # Actual chart-cap detection on the original reduced prime support
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- Original prime-supported classes are detected by actual chart-normal caps
on the actual smooth support locus, including singular reduced components.
The higher-codimension boundary is constructed from the component itself.
Source: Fulton, Intersection Theory, §19.1; Hatcher, §3.3. -/
theorem prime_supported_class_eq_of_chart_caps (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r) (z : X.left) (hz : Order.coheight z = p)
    (α β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))ᶜ) (2 * p))
    (hcaps : ∀ (x : ComplexPoint X), x ∈ cycleComponentSmoothSupportAmbientOpen X z →
      ∀ (hxS : x ∈ a3b4_cycleSupport X.hom
        (Function.locallyFinsuppWithin.single z (1 : ℚ))),
      ∃ (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
        (hx : x ∈ e.source)
        (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom
          (Function.locallyFinsuppWithin.single z (1 : ℚ)) ↔ (e y).2 = 0),
        a3b4_IsHolChart X.hom e ∧
        let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
        let L := ambientChartCanonicalCapLinear X p r hX e x hx ((hS x hx).mp hxS)
          (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))) hS W
          (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx) W.isOpen
          (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx)
        L α = L β) : α = β := by
  let γ : AlgebraicCycle X.left ℚ := Function.locallyFinsuppWithin.single z 1
  let B := cycleComponentSingularAmbientClosedFiltration X z 0
  have hBR : B = reducedClosedSingularRemainder X.hom ⟨closure {z}, isClosed_closure⟩ := rfl
  have hc : ∀ ξ ∈ γ.support, (p : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    exact ((a3m_single_mem_codimCycles X.left p z hz) ξ hξ).symm.le
  have hBS : B ≤ a3b4a_classAlgebraicSupport X.hom γ := by
    intro a ha
    have haC : a ∈ closure ({z} : Set X.left) :=
      reducedClosedSingularRemainder_le X.hom _ (hBR ▸ ha)
    change a ∈ ⋃ ξ ∈ γ.support, closure {ξ}
    refine Set.mem_iUnion₂.mpr ⟨z, ?_, haC⟩
    change Function.locallyFinsuppWithin.single z (1 : ℚ) z ≠ 0
    simpa only [Function.locallyFinsuppWithin.single_apply, ite_true] using
      (one_ne_zero : (1 : ℚ) ≠ 0)
  have hcB : ∀ a ∈ B, ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight a := by
    intro a ha
    exact a3b4a_classComponent_boundary_coheight X.hom z p hz.ge a (hBR ▸ ha)
  apply supported_class_eq_of_chart_caps X γ p r hX hc B hBS hcB α β
  intro x hxS hxB
  have hx : x ∈ cycleComponentSmoothSupportAmbientOpen X z := hxB
  exact hcaps x hx hxS

end HodgeLean.Foundations.Motives
