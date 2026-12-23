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

/-- The original chart cap has coefficient equal to evaluation on the actual
flattened normal disk, without any choice of a local basis.
Source: Hatcher, Algebraic Topology, §3.3; Bott--Tu, §6. -/
theorem chartCanonicalNormalCapLinear_flattened_evaluation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : ComplexPoint X) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set (ComplexPoint X)) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart X.hom e) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
    let hW := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx
    ∀ α : RelativeCohomology ℚ (neighborhoodSupportComplementPair W S) (2 * p),
      chartCanonicalNormalCapLinear X p r hX e x hx hx0 S hS W hW W.isOpen
        (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx) α =
      (relativeCohomologyEquivDualHomology ℚ _ (2 * p) α
        (flattenedSupportNormalClass (Fin r → ℂ) p e x hx S hS hx0)) •
          standardComplexLocalClass ℚ r := by
  dsimp only
  intro α
  let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
  let hW := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx
  let a := relativeCohomologyEquivDualHomology ℚ _ (2 * p) α
    (flattenedSupportNormalClass (Fin r → ℂ) p e x hx S hS hx0)
  have hα := a3b4a_classLocal_eq_smul_normalCoclass e S hS x hx
    ((hS x hx).mpr hx0) α a rfl
  conv_lhs => rw [hα, map_smul, chartCanonicalNormalCapLinear_normalCoclass X p r hX e x hx hx0 S hS
    W hW W.isOpen (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx) he]

end HodgeLean.Foundations.Motives
