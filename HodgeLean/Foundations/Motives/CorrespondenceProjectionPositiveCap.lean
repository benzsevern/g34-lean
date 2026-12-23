module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionPositiveCapOffBoundary
public import HodgeLean.Foundations.Motives.CorrespondencePrimeCapBoundaryExtension

@[expose] public section

/-! # Original positive-degree projection caps at every support point
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The residue-degree normalization of the original positive-degree
supported projection trace holds at every point of every specified chart.
Source: Fulton, Intersection Theory, Proposition 7.1 and Example 7.1.10;
Hatcher, Algebraic Topology, §3.3; Serre, GAGA, §2. -/
theorem canonical_prime_projection_positive_cap
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n q : ℕ) [SmoothOfRelativeDimension n X.hom]
    (hX : dim X.left = n) (hn : 0 < n)
    (w : (gagam_product X Y).left)
    (hdeg : a1p_degree (CartesianMonoidalCategory.snd X Y).left w ≠ 0) :
    let Γ := a3b4_cycleSupport (gagam_product X Y).hom
      (Function.locallyFinsuppWithin.single w (1 : ℚ))
    let T := (complexPointProdHomeomorph X Y) '' Γ
    let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
      ∀ (δ : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Γᶜ)
        (2 * (n + (q + 1)))),
      a3b4_IsCycleClass (gagam_product X Y).hom
        (Function.locallyFinsuppWithin.single w (1 : ℚ)) (n + (q + 1)) δ →
      ∀ (hTS : ∀ a ∈ T, a.2 ∈ S) (x : ComplexPoint Y),
      ∀ (hxS : x ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w)),
      ∀ (r : ℕ) (hY : dim Y.left = (q + 1) + r)
      (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin (q + 1) → ℂ)))
      (hx : x ∈ e.source)
      (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0),
      a3b4_IsHolChart Y.hom e →
      let W := flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx
      ambientChartCanonicalCapLinear Y (q + 1) r hY e x hx
        ((hS x hx).mp (by
          change x ∈ a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
            ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
          rwa [prime_cycle_analytic_support])) S hS W
        (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) (q + 1) e x hx)
        W.isOpen (mem_flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx)
        (canonicalSupportedProductTraceDegree X n hX hn (TopCat.of (ComplexPoint Y))
          T S hTS (2 * (q + 1)) (2 * (n + (q + 1))) (by omega)
          (relativeCohomologyMap ℚ (2 * (n + (q + 1)))
            (productSupportComparisonPair X Y Γ) δ)) =
        (a1p_degree (CartesianMonoidalCategory.snd X Y).left w : ℚ) •
          standardComplexLocalClass ℚ r := by
  dsimp only
  obtain ⟨B, _, hwB, hcap⟩ := canonical_prime_projection_positive_cap_off_boundary
    X Y n q hX hn w hdeg
  intro δ hδ hTS x hxS r hY e hx hS he
  let Γ := a3b4_cycleSupport (gagam_product X Y).hom
    (Function.locallyFinsuppWithin.single w (1 : ℚ))
  let T := (complexPointProdHomeomorph X Y) '' Γ
  let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
    ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
  let α := canonicalSupportedProductTraceDegree X n hX hn (TopCat.of (ComplexPoint Y))
    T S hTS (2 * (q + 1)) (2 * (n + (q + 1))) (by omega)
    (relativeCohomologyMap ℚ (2 * (n + (q + 1))) (productSupportComparisonPair X Y Γ) δ)
  have hxS' : x ∈ S := by
    change x ∈ a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
    rwa [prime_cycle_analytic_support]
  refine prime_supported_chart_cap_extend_off_boundary Y
    ((CartesianMonoidalCategory.snd X Y).left w) B hwB (q + 1) r hY e S
    (prime_cycle_analytic_support Y _) hS he α
    (a1p_degree (CartesianMonoidalCategory.snd X Y).left w : ℚ) ?_ x hx hxS'
  intro y hy hyS hyB
  have hycomp : y ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w) := by
    change y ∈ a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)) at hyS
    rwa [prime_cycle_analytic_support] at hyS
  exact hcap δ hδ hTS y hycomp hyB r hY e hy hS he

example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
