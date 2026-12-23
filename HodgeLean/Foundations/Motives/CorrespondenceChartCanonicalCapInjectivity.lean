module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapNormalCoclass
public import HodgeLean.Adapters.NormalConeB4aClassNormalization

@[expose] public section

/-! # Detection by the actual local chart-normal cap
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On the original flattened-support neighbourhood, the actual chart-normal
cap detects every supported class, including arbitrary rational multiples.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6, local Thom duality. -/
theorem chartCanonicalNormalCapLinear_flattened_injective (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart X.hom e) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
    Function.Injective (chartCanonicalNormalCapLinear X p r hX e x hx hx0 S hS W
      (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx) W.isOpen
      (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx)) := by
  dsimp only
  intro α β h
  let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
  let hW := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx
  let hxW := mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
  let L := chartCanonicalNormalCapLinear X p r hX e x hx hx0 S hS W hW W.isOpen hxW
  let N := flattenedSupportNormalClass (Fin r → ℂ) p e x hx S hS hx0
  let a := relativeCohomologyEquivDualHomology ℚ _ (2 * p) α N
  let b := relativeCohomologyEquivDualHomology ℚ _ (2 * p) β N
  have hxS : x ∈ S := (hS x hx).mpr hx0
  have hα := a3b4a_classLocal_eq_smul_normalCoclass e S hS x hx hxS α a rfl
  have hβ := a3b4a_classLocal_eq_smul_normalCoclass e S hS x hx hxS β b rfl
  have hL : L (chartNormalProjectionCoclass (Fin r → ℂ) p e S hS W hW) =
      standardComplexLocalClass ℚ r :=
    chartCanonicalNormalCapLinear_normalCoclass X p r hX e x hx hx0 S hS W hW W.isOpen hxW he
  change L α = L β at h
  rw [hα, hβ, map_smul, map_smul, hL] at h
  have hab : a = b := (smul_left_injective ℚ (standardComplexLocalClass_ne_zero_for_chart r)) h
  rw [hα, hβ, hab]

end HodgeLean.Foundations.Motives
