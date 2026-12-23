module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeBoundaryAnalyticDensity
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCapEvaluation
public import HodgeLean.Adapters.NormalConeB4aGysinEvaluationLocal

@[expose] public section

/-! # Exact original prime chart caps extend across algebraic boundaries
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A coefficient computed off an algebraic boundary is the coefficient of
the same original supported class at every point of the specified support chart.
Source: Hatcher, Algebraic Topology, §3.3, local constancy of oriented normal
coefficients; Serre, GAGA, §2, analytic density of algebraic opens. -/
theorem prime_supported_chart_cap_extend_off_boundary
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (z : X.left) (B : Closeds X.left) (hzB : z ∉ B)
    (p r : ℕ) (hX : dim X.left = p + r)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (S : Set (ComplexPoint X)) (hSprime : S = cycleComponentSupport X z)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (he : a3b4_IsHolChart X.hom e)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) Sᶜ) (2 * p))
    (a : ℚ)
    (hgeneric : ∀ (y : ComplexPoint X) (hy : y ∈ e.source) (hyS : y ∈ S),
      y.underlying ∉ B →
      let W := flattenedSupportNeighborhood (Fin r → ℂ) p e y hy
      ambientChartCanonicalCapLinear X p r hX e y hy ((hS y hy).mp hyS) S hS W
        (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e y hy) W.isOpen
        (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e y hy) β =
        a • standardComplexLocalClass ℚ r)
    (x : ComplexPoint X) (hx : x ∈ e.source) (hxS : x ∈ S) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
    ambientChartCanonicalCapLinear X p r hX e x hx ((hS x hx).mp hxS) S hS W
      (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx) W.isOpen
      (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx) β =
      a • standardComplexLocalClass ℚ r := by
  let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
  have hxW : x ∈ W := mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
  have hxcomp : x ∈ cycleComponentSupport X z := hSprime ▸ hxS
  obtain ⟨y, hyW, hycomp, hyB⟩ :=
    prime_support_exists_off_boundary_in_open X z B hzB W W.isOpen x hxW hxcomp
  have hy : y ∈ e.source := flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx hyW
  have hyS : y ∈ S := hSprime.symm ▸ hycomp
  have hv := hgeneric y hy hyS hyB
  have hyval := ambientChartCanonicalCapLinear_flattened_evaluation X p r hX e y hy
    ((hS y hy).mp hyS) S hS he β
  have hcoeff := (smul_left_injective ℚ (standardComplexLocalClass_ne_zero_for_chart r))
    (hyval.symm.trans hv)
  have hc := a3b4a_gysin_normal_evaluation_locally_constant e S hS x hx hxS β y hy hyS hyW
  have hxval := ambientChartCanonicalCapLinear_flattened_evaluation X p r hX e x hx
    ((hS x hx).mp hxS) S hS he β
  exact hxval.trans (congrArg (fun t : ℚ => t • standardComplexLocalClass ℚ r)
    (hc.symm.trans hcoeff))

example := normalized_prime_fixed_flattened_chart_cap

end HodgeLean.Foundations.Motives
