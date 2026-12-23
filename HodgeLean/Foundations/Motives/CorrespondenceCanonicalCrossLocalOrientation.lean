module

public import HodgeLean.Foundations.Motives.CorrespondenceAnalyticProductCoclassEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPointCrossPairing
public import HodgeLean.Foundations.Motives.CorrespondenceChartLocalClassScalar
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAnalyticChartOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalCrossChecks
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomology
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductSubset

@[expose] public section

/-! # Local complex orientation of the canonical top-cycle cross disk
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original top-cycle cross a complex normal disk has coefficient one
in every holomorphic product chart, at every source point.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4;
Fulton, Intersection Theory, §§7.1, 8.2, transverse multiplicity one. -/
theorem canonical_top_cross_disk_local_orientation_aux
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n q m : ℕ) [SmoothOfRelativeDimension n X.hom]
    (hX : dim X.left = n) (hn : 0 < n) (hm : n + (q + 1) = m)
    (x : ComplexPoint X)
    (e : OpenPartialHomeomorph (ComplexPoint X × (Fin (q + 1) → ℂ)) (Fin m → ℂ))
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (q + 1) → ℂ))
      𝓘(ℂ, Fin m → ℂ) ω e e.source)
    (hx : (x, (0 : Fin (q + 1) → ℂ)) ∈ e.source) :
    let R : rightProductPair (TopCat.of (ComplexPoint X)) (puncturedPair ℂ (q + 1)) ⟶
        pointComplementPair (x, (0 : Fin (q + 1) → ℂ)) :=
      (rightProductPairSubsetIso (TopCat.of (ComplexPoint X))
        (TopCat.of (Fin (q + 1) → ℂ)) ({0}ᶜ)).hom ≫
      TopPair.ofSubsetHom (𝟙 _) (by
        intro y hy hpoint
        have hy0 : y.2 ≠ 0 := hy
        exact hy0 (congrArg Prod.snd hpoint))
    ((show 2 * n + ((2 * q + 1) + 1) = 2 * m by omega) ▸
      relativeHomologyMap ℚ (2 * n + ((2 * q + 1) + 1)) R
        (rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X))
          (puncturedPair ℂ (q + 1)) (2 * n) (2 * q + 1) ⟨n, by omega⟩ (by omega)
          (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
          (by convert standardComplexLocalClass ℚ (q + 1) using 1 <;> omega))) =
      localClassOfChart m e (x, (0 : Fin (q + 1) → ℂ)) hx := by
  subst m
  let A := TopCat.of (ComplexPoint X)
  let V := TopCat.of (Fin (q + 1) → ℂ)
  let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
  let T : Closeds V := ⟨{0}, isClosed_singleton⟩
  let P := pointComplementPair (x, (0 : Fin (q + 1) → ℂ))
  let k := 2 * n + ((2 * q + 1) + 1)
  let hd : k = 2 * (n + (q + 1)) := by dsimp [k]; omega
  let hs : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
  let R : rightProductPair A (puncturedPair ℂ (q + 1)) ⟶ P :=
    (rightProductPairSubsetIso A V ({0}ᶜ)).hom ≫
      TopPair.ofSubsetHom (𝟙 _) (by
        intro y hy hpoint
        have hy0 : y.2 ≠ 0 := hy
        exact hy0 (congrArg Prod.snd hpoint))
  let β : RelativeCohomology ℚ (puncturedPair ℂ (q + 1)) ((2 * q + 1) + 1) :=
    hs ▸ normalizedPointCoclass (q + 1)
  let w : RelativeHomology ℚ (puncturedPair ℂ (q + 1)) ((2 * q + 1) + 1) :=
    hs ▸ standardComplexLocalClass ℚ (q + 1)
  let γ := relativeExternalCup A V S T (2 * n) ((2 * q + 1) + 1)
    (analyticPointLocalCoclass X n x) β
  let Γ := relativeCohomologyMap ℚ k (externalPointSupportPair A V x 0) γ
  let v := relativeHomologyMap ℚ k R
    (rightRelativeCrossHomologyPositive A (puncturedPair ℂ (q + 1)) (2 * n) (2 * q + 1)
      ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
      (canonicalTopCycleChain_boundary X n hX) w)
  have hR : R ≫ externalPointSupportPair A V x 0 = relativeExternalSupportPair A V S T := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      rfl
    · ext y
      rfl
  have hv : relativeCohomologyEquivDualHomology ℚ P k Γ v = 1 :=
    canonicalTopCycleChain_externalCup_point_pair_evaluation X n hX hn (q + 1) (2 * q + 1) hs x R hR
  let l := localChart X n x
  have hlx : x ∈ l.source := mem_localChart_source X n x
  have hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source :=
    contMDiffOn_chart (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := x)
  have hΓ : relativeCohomologyEquivDualHomology ℚ P k Γ
      (hd.symm ▸ localClassOfChart (n + (q + 1)) e (x, 0) hx) = 1 :=
    analyticProductChart_external_coclass_evaluation n (q + 1) ((2 * q + 1) + 1) hs
      l hl e he x hlx hx
  have hscalar := chart_local_class_eq_evaluation_smul (n + (q + 1)) k hd.symm e (x, 0) hx
    (relativeCohomologyEquivDualHomology ℚ P k Γ) hΓ v
  have hvs : v = hd.symm ▸ localClassOfChart (n + (q + 1)) e (x, 0) hx := by
    have hvalue := congrArg (fun c : ℚ => c •
      (hd.symm ▸ localClassOfChart (n + (q + 1)) e (x, 0) hx)) hv
    exact hscalar.trans (hvalue.trans (one_smul ℚ _))
  have heq₁ : HEq (hd ▸ v) v :=
    eqRec_heq (φ := fun t => RelativeHomology ℚ P t) hd v
  have heq₂ : HEq (hd.symm ▸ localClassOfChart (n + (q + 1)) e (x, 0) hx)
      (localClassOfChart (n + (q + 1)) e (x, 0) hx) :=
    eqRec_heq (φ := fun t => RelativeHomology ℚ P t) hd.symm
      (localClassOfChart (n + (q + 1)) e (x, 0) hx)
  have hcast : hd ▸ v = localClassOfChart (n + (q + 1)) e (x, 0) hx :=
    eq_of_heq (heq₁.trans ((heq_of_eq hvs).trans heq₂))
  exact hcast

example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
