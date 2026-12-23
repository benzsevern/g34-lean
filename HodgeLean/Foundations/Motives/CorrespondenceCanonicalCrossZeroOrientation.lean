module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPointExternalPairingZero
public import HodgeLean.Foundations.Motives.CorrespondenceAnalyticProductCoclassEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceChartLocalClassScalar
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAnalyticChartOrientation

@[expose] public section

/-! # Actual canonical cross orientation with a zero-dimensional normal class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original canonical top chain crossed with the actual degree-zero
complex normal class has coefficient one in every specified analytic product chart.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3; Griffiths--Harris, §0.4. -/
theorem canonical_top_cross_zero_local_orientation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n) (hn : 0 < n)
    (x : ComplexPoint X)
    (e : OpenPartialHomeomorph (ComplexPoint X × (Fin 0 → ℂ)) (Fin (n + 0) → ℂ))
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin 0 → ℂ))
      𝓘(ℂ, Fin (n + 0) → ℂ) ω e e.source)
    (hx : (x, (0 : Fin 0 → ℂ)) ∈ e.source) :
    let R : rightProductPair (TopCat.of (ComplexPoint X)) (puncturedPair ℂ 0) ⟶
      pointComplementPair (x, (0 : Fin 0 → ℂ)) :=
      (rightProductPairSubsetIso (TopCat.of (ComplexPoint X)) (TopCat.of (Fin 0 → ℂ)) ({0}ᶜ)).hom ≫
        TopPair.ofSubsetHom (𝟙 _) (by
          intro y hy hpoint
          have hy0 : y.2 ≠ 0 := hy
          exact hy0 (congrArg Prod.snd hpoint))
    ((show 2 * n + 0 = 2 * (n + 0) by omega) ▸
      relativeHomologyMap ℚ (2 * n + 0) R
        (rightRelativeCrossHomologyDegreeZero (TopCat.of (ComplexPoint X)) (puncturedPair ℂ 0)
          (2 * n) ⟨n, by omega⟩ (by omega)
          (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
          (standardComplexLocalClass ℚ 0))) = localClassOfChart (n + 0) e (x, 0) hx := by
  let A := TopCat.of (ComplexPoint X)
  let V := TopCat.of (Fin 0 → ℂ)
  let S : Closeds (ComplexPoint X) := ⟨{x}, isClosed_singleton⟩
  let T : Closeds V := ⟨{0}, isClosed_singleton⟩
  let P := pointComplementPair (x, (0 : Fin 0 → ℂ))
  let k := 2 * n + 0
  have hd : k = 2 * (n + 0) := rfl
  let R : rightProductPair A (puncturedPair ℂ 0) ⟶ P :=
    (rightProductPairSubsetIso A V ({0}ᶜ)).hom ≫ TopPair.ofSubsetHom (𝟙 _) (by
      intro y hy hpoint
      have hy0 : y.2 ≠ 0 := hy
      exact hy0 (congrArg Prod.snd hpoint))
  let γ := relativeExternalCup A V S T (2 * n) 0
    (analyticPointLocalCoclass X n x) (normalizedPointCoclass 0)
  let Γ := relativeCohomologyMap ℚ k (externalPointSupportPair A V x 0) γ
  let C := rightRelativeCrossHomologyDegreeZero A (puncturedPair ℂ 0) (2 * n)
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX) (standardComplexLocalClass ℚ 0)
  let v := relativeHomologyMap ℚ k R C
  have hR : R ≫ externalPointSupportPair A V x 0 = relativeExternalSupportPair A V S T := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext y <;> rfl
  have hmap : relativeHomologyMap ℚ k (externalPointSupportPair A V x 0) v =
      relativeHomologyMap ℚ k (relativeExternalSupportPair A V S T) C := by
    have hh := congrArg (fun f => relativeHomologyMap ℚ k f C) hR
    simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hh
    exact hh
  have hext := canonicalTopCycleChain_point_externalCup_cross_zero_evaluation X n hX hn x V T
    (normalizedPointCoclass 0) (standardComplexLocalClass ℚ 0)
  have hv : relativeCohomologyEquivDualHomology ℚ P k Γ v = 1 := by
    dsimp only [Γ]
    rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap, hmap]
    exact hext.trans (normalizedPointCoclass_standard_evaluation 0)
  let l := localChart X n x
  have hlx : x ∈ l.source := mem_localChart_source X n x
  have hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source :=
    contMDiffOn_chart (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := x)
  have hΓ : relativeCohomologyEquivDualHomology ℚ P k Γ
      (hd.symm ▸ localClassOfChart (n + 0) e (x, 0) hx) = 1 :=
    analyticProductChart_external_coclass_evaluation n 0 0 rfl l hl e he x hlx hx
  have hscalar := chart_local_class_eq_evaluation_smul (n + 0) k hd.symm e (x, 0) hx
    (relativeCohomologyEquivDualHomology ℚ P k Γ) hΓ v
  rw [hv, one_smul] at hscalar
  have heq₁ : HEq (hd ▸ v) v :=
    eqRec_heq (φ := fun t => RelativeHomology ℚ P t) hd v
  have heq₂ : HEq (hd.symm ▸ localClassOfChart (n + 0) e (x, 0) hx)
      (localClassOfChart (n + 0) e (x, 0) hx) :=
    eqRec_heq (φ := fun t => RelativeHomology ℚ P t) hd.symm
      (localClassOfChart (n + 0) e (x, 0) hx)
  exact eq_of_heq (heq₁.trans ((heq_of_eq hscalar).trans heq₂))

example := @canonical_top_cross_zero_local_orientation

end HodgeLean.Foundations.Motives
