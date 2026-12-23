module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskPair

@[expose] public section

/-! # Exact original normal classes under radial disk parametrizations -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual radially parametrized ambient disk represents the original
flattened-support normal generator with exact coefficient one.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
theorem compressedNormalDiskPair_normalClass {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (V : Set (Fin c → ℂ))
    (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target ∧
      e.symm ((e x).1, v) ∈ flattenedSupportNeighborhood (Fin r → ℂ) c e x hx)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin c → ℂ) ρ ⊆ V) :
    relativeHomologyMap ℚ (2 * c)
      (compressedNormalDiskPair r c e S hS x V (fun v hv => (hV v hv).1) ρ hρ hball)
      (standardComplexLocalClass ℚ c) =
      relativeHomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e x hx) S)
        (flattenedSupportNormalClass (Fin r → ℂ) c e x hx S hS hx0) := by
  let W := flattenedSupportNeighborhood (Fin r → ℂ) c e x hx
  let R := radialTargetPointPairMap c V 0 ρ hρ hball 0 0
    (OpenPartialHomeomorph.univBall_apply_zero _ _)
  let B := chartNormalFiberPair c e S hS (e x).1 W V hV
  let I := a3b4_neighborhoodPairMap W S
  have htranslation : translationPointComplementPairMap (Fin c → ℂ) 0 = 𝟙 (puncturedPair ℂ c) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v
      apply Subtype.ext
      exact add_zero v.1
    · ext v
      let w : Fin c → ℂ := v
      exact add_zero w
  have hrad : relativeHomologyMap ℚ (2 * c)
      (R ≫ neighborhoodPointComplementPairMap V 0) (standardComplexLocalClass ℚ c) =
      standardComplexLocalClass ℚ c := by
    have h := radialTargetPointPairMap_normalization c V 0 ρ hρ hball 0 0
      (OpenPartialHomeomorph.univBall_apply_zero _ _)
    rw [htranslation, relativeHomologyMap_id, LinearMap.id_apply] at h
    simpa only [relativeHomologyMap_comp, LinearMap.comp_apply] using h
  have hN : relativeHomologyMap ℚ (2 * c) B
      (relativeHomologyMap ℚ (2 * c) R (standardComplexLocalClass ℚ c)) =
      flattenedSupportNormalClass (Fin r → ℂ) c e x hx S hS hx0 := by
    apply chartNormalProjection_relativeHomologyMap_injective (Fin r → ℂ) c e S hS x hx hx0
    rw [chartNormalProjection_normalClass, ← LinearMap.comp_apply, ← relativeHomologyMap_comp,
      chartNormalFiber_comp_projection, ← LinearMap.comp_apply, ← relativeHomologyMap_comp]
    exact hrad
  have hpair : R ≫ (B ≫ I) =
      compressedNormalDiskPair r c e S hS x V (fun v hv => (hV v hv).1) ρ hρ hball := by
    exact congrArg (R ≫ ·) (chartNormalFiberPair_to_ambientNormalDiskPair r c e S hS x W V hV)
  have hmap := congrArg (fun f => relativeHomologyMap ℚ (2 * c) f (standardComplexLocalClass ℚ c)) hpair
  have hmap' : relativeHomologyMap ℚ (2 * c) I
      (relativeHomologyMap ℚ (2 * c) B
        (relativeHomologyMap ℚ (2 * c) R (standardComplexLocalClass ℚ c))) =
      relativeHomologyMap ℚ (2 * c)
        (compressedNormalDiskPair r c e S hS x V (fun v hv => (hV v hv).1) ρ hρ hball)
        (standardComplexLocalClass ℚ c) := by
    simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hmap
    with_unfolding_all exact hmap
  exact hmap'.symm.trans (congrArg (fun z => relativeHomologyMap ℚ (2 * c) I z) hN)

end HodgeLean.Foundations.Motives
