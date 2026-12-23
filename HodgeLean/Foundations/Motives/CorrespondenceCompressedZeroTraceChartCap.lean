module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceZeroEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCapEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskClass
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskMap
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportZeroCrossEvaluation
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
theorem canonicalSupportedProductTraceZero_compressed_chart_cap
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n r : ℕ) (hX : dim X.left = n) (hn : 0 < n)
    (hY : dim Y.left = 0 + r)
    (T : Set (ComplexPoint X × ComplexPoint Y)) (S : Set (ComplexPoint Y))
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
      (2 * n + 0))
    (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin 0 → ℂ)))
    (x : ComplexPoint Y) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (he : a3b4_IsHolChart Y.hom e)
    (V : Set (Fin 0 → ℂ))
    (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target ∧
      e.symm ((e x).1, v) ∈ flattenedSupportNeighborhood (Fin r → ℂ) 0 e x hx)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin 0 → ℂ) ρ ⊆ V)
    (A : Set (ComplexPoint X × (Fin 0 → ℂ)))
    (hA0 : ∀ z ∈ A, z.2 ∈ ({0} : Set (Fin 0 → ℂ)))
    (hFA : ∀ z : ComplexPoint X × (Fin 0 → ℂ),
      (z.1, compressedNormalDiskMap r 0 e S hS x V
        (fun v hv => (hV v hv).1) ρ hρ hball z.2) ∈ T → z ∈ A) :
    let W := flattenedSupportNeighborhood (Fin r → ℂ) 0 e x hx
    let D := compressedNormalDiskPair r 0 e S hS x V
      (fun v hv => (hV v hv).1) ρ hρ hball
    let F : C(ComplexPoint X × (Fin 0 → ℂ), ComplexPoint X × ComplexPoint Y) :=
      ⟨fun z => (z.1, D.hom.right z.2),
        continuous_fst.prodMk (D.hom.right.hom.continuous.comp continuous_snd)⟩
    let k := 2 * n + 0
    ambientChartCanonicalCapLinear Y 0 r hY e x hx hx0 S hS W
      (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) 0 e x hx) W.isOpen
      (mem_flattenedSupportNeighborhood (Fin r → ℂ) 0 e x hx)
      (canonicalSupportedProductTraceZero X n hX hn (TopCat.of (ComplexPoint Y))
        T S hTS β) =
      (relativeCohomologyEquivDualHomology ℚ _ k
        (relativeCohomologyMap ℚ k
          (a3b4_supportPairMap (TopCat.ofHom F) A T hFA) β)
        (relativeHomologyMap ℚ k
          (productSupportEnlargement (TopCat.of (ComplexPoint X))
            (TopCat.of (Fin 0 → ℂ)) A {0} hA0)
          (rightRelativeCrossHomologyDegreeZero (TopCat.of (ComplexPoint X))
            (puncturedPair ℂ 0) (2 * n) ⟨n, by omega⟩ (by omega)
            (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
            (standardComplexLocalClass ℚ 0)))) • standardComplexLocalClass ℚ r := by
  dsimp only
  rw [ambientChartCanonicalCapLinear_flattened_evaluation Y 0 r hY e x hx hx0 S hS he]
  congr 1
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    canonicalSupportedProductTraceZero_evaluation]
  rw [← compressedNormalDiskPair_normalClass r 0 e S hS x hx hx0 V hV ρ hρ hball]
  exact productSupport_cross_zero_evaluation_naturality
    (TopCat.of (ComplexPoint X)) (TopCat.of (Fin 0 → ℂ))
    (TopCat.of (ComplexPoint Y)) {0} S
    (compressedNormalDiskPair r 0 e S hS x V
      (fun v hv => (hV v hv).1) ρ hρ hball)
    A T hA0 hTS hFA (2 * n) ⟨n, by omega⟩ (by omega)
    (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
    (standardComplexLocalClass ℚ 0) β

example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
