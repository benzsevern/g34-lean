module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceChartCap
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskClass
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskMap
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportCrossEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalCrossChecks

@[expose] public section

/-! # Actual supported trace caps through compressed normal slices
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The specified canonical supported trace cap is the original compressed
slice evaluation, with the original inverse-image support retained.
Source: Hatcher, Algebraic Topology, §3.2; Bott--Tu, Differential Forms in
Algebraic Topology, §6. -/
theorem canonicalSupportedProductTracePositive_compressed_chart_cap
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n q r : ℕ) (hX : dim X.left = n) (hn : 0 < n)
    (hY : dim Y.left = (q + 1) + r)
    (T : Set (ComplexPoint X × ComplexPoint Y)) (S : Set (ComplexPoint Y))
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
      (2 * n + ((2 * q + 1) + 1)))
    (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin (q + 1) → ℂ)))
    (x : ComplexPoint Y) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart Y.hom e)
    (V : Set (Fin (q + 1) → ℂ))
    (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target ∧
      e.symm ((e x).1, v) ∈ flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin (q + 1) → ℂ) ρ ⊆ V)
    (A : Set (ComplexPoint X × (Fin (q + 1) → ℂ)))
    (hA0 : ∀ z ∈ A, z.2 ∈ ({0} : Set (Fin (q + 1) → ℂ)))
    (hFA : ∀ z : ComplexPoint X × (Fin (q + 1) → ℂ),
      (z.1, compressedNormalDiskMap r (q + 1) e S hS x V
        (fun v hv => (hV v hv).1) ρ hρ hball z.2) ∈ T → z ∈ A) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx
    let D := compressedNormalDiskPair r (q + 1) e S hS x V
      (fun v hv => (hV v hv).1) ρ hρ hball
    let F : C(ComplexPoint X × (Fin (q + 1) → ℂ), ComplexPoint X × ComplexPoint Y) :=
      ⟨fun z => (z.1, D.hom.right z.2),
        continuous_fst.prodMk (D.hom.right.hom.continuous.comp continuous_snd)⟩
    let k := 2 * n + ((2 * q + 1) + 1)
    ambientChartCanonicalCapLinear Y (q + 1) r hY e x hx hx0 S hS W
      (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) (q + 1) e x hx) W.isOpen
      (mem_flattenedSupportNeighborhood (Fin r → ℂ) (q + 1) e x hx)
      (canonicalSupportedProductTracePositive X n hX hn (TopCat.of (ComplexPoint Y))
        T S hTS (2 * q + 1) β) =
      (relativeCohomologyEquivDualHomology ℚ _ k
        (relativeCohomologyMap ℚ k
          (a3b4_supportPairMap (TopCat.ofHom F) A T hFA) β)
        (relativeHomologyMap ℚ k
          (productSupportEnlargement (TopCat.of (ComplexPoint X))
            (TopCat.of (Fin (q + 1) → ℂ)) A {0} hA0)
          (rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X))
            (puncturedPair ℂ (q + 1)) (2 * n) (2 * q + 1) ⟨n, by omega⟩ (by omega)
            (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
            (standardComplexLocalClass ℚ (q + 1))))) • standardComplexLocalClass ℚ r := by
  dsimp only
  rw [canonicalSupportedProductTracePositive_chart_cap X Y n q r hX hn hY T S hTS β e x hx hx0 hS he]
  congr 1
  rw [← compressedNormalDiskPair_normalClass r (q + 1) e S hS x hx hx0 V hV ρ hρ hball]
  exact productSupport_cross_evaluation_naturality
    (TopCat.of (ComplexPoint X)) (TopCat.of (Fin (q + 1) → ℂ))
    (TopCat.of (ComplexPoint Y)) {0} S
    (compressedNormalDiskPair r (q + 1) e S hS x V
      (fun v hv => (hV v hv).1) ρ hρ hball)
    A T hA0 hTS hFA (2 * n) (2 * q + 1) ⟨n, by omega⟩ (by omega)
    (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
    (standardComplexLocalClass ℚ (q + 1)) β

example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
