module

public import HodgeLean.Adapters.KleimanProductIntersectionChart
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DenseCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5PrimeNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCup
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SchemeProductCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5EnlargedNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorSupportEq
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SmoothPairs
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartOffSupport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartZero
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartDimension
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Inverse
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Image
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartComparison

@[expose] public section

/-! # Exterior product normalization comparison
-/
noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

theorem a3b5_componentClass_isCycleClass_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (x : X.left) (hx : Order.coheight x = p) :
    ∃ h : (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ⊆
        a3b4_cycleSupport X.hom
          (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance),
      a3b4_IsCycleClass X.hom
        (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) p
        (a3b5_enlarge (T := a3b4_an X.hom) h (2 * p)
          (ccm16_supportedComparison X (cycleComponentAnalyticClosedSupport X x) (2 * p)
            (cycleComponentSupportedInjectiveClass X x hx))) := by
  let S := cycleComponentAnalyticClosedSupport X x
  have hsupport : a3b4_cycleSupport X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) =
      (S : Set (ComplexPoint X)) := a3b5_prime_imageCycle_support X.hom x
  have hS : (S : Set (ComplexPoint X)) ⊆ a3b4_cycleSupport X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) := hsupport.symm.subset
  refine ⟨hS, ?_⟩
  unfold a3b4_IsCycleClass
  generalize a3b4_cycleSupport X.hom
    (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) = G at hsupport hS ⊢
  cases hsupport
  intro r e he a hae ha hhol
  refine ⟨e.source, Set.Subset.refl _, e.open_source, hae, ?_⟩
  dsimp only [S]
  rw [a3b5_enlarge_self, a3b5_prime_imageCycle_multiplicity X.hom x a ha, one_smul]
  refine (a3b5_comparison_restrict X S (2 * p) e.source
    (cycleComponentSupportedInjectiveClass X x hx)).trans ?_
  let U : Opens (ComplexPoint X) := ⟨e.source, e.open_source⟩
  have hglobal := hc9k_weighted_chart_eq_of_local X p x hx U 1
    (chartNormalProjectionCoclass (Fin r → ℂ) p e (S : Set (ComplexPoint X)) he
      (U : Set (ComplexPoint X)) (Set.Subset.refl _))
  simp only [one_smul] at hglobal
  apply hglobal
  intro b hbU hbS hbB
  obtain ⟨e₀, he₀, hbe₀, hA, _, W₀, hbW₀, hW₀e, hW₀⟩ :=
    hc9k_cc_componentClass_restrict_normalChart X p x hx b hbB hbS
  obtain ⟨V₀, hV₀, hbV₀, hhol₀⟩ := a3b5_holChart_of_analyticAt X e₀ b hbe₀ hA
  let e₁ := e₀.restrOpen V₀ hV₀
  have he₁ : ∀ y ∈ e₁.source, y ∈ (S : Set (ComplexPoint X)) ↔ (e₁ y).2 = 0 :=
    fun y hy => he₀ y hy.1
  obtain ⟨V, hVe, hVe₁, hVo, hbV, hV⟩ := a3b5_holChart_coclass_eq_aux X.hom
    e e₁ (S : Set (ComplexPoint X)) he he₁ hhol hhol₀ b hbU ⟨hbe₀, hbV₀⟩
  let N : Opens (ComplexPoint X) := ⟨V ∩ W₀, hVo.inter W₀.isOpen⟩
  have hNV : (N : Set (ComplexPoint X)) ⊆ V := Set.inter_subset_left
  have hNW₀ : (N : Set (ComplexPoint X)) ⊆ W₀ := Set.inter_subset_right
  have hNU : N ≤ U := hNV.trans hVe
  refine ⟨N, ⟨hbV, hbW₀⟩, hNU, ?_⟩
  rw [chartNormalProjectionCoclass_restrict]
  have hN := congrArg (relativeCohomologyMap ℚ (2 * p)
    (neighborhoodSupportInclusionPairMap hNV (S : Set (ComplexPoint X)))) hV
  rw [chartNormalProjectionCoclass_restrict, chartNormalProjectionCoclass_restrict] at hN
  have hN₀ := congrArg (relativeCohomologyMap ℚ (2 * p)
    (neighborhoodSupportInclusionPairMap hNW₀ (cycleComponentSupport X x))) hW₀
  rw [hc9k_restrict_restrict, chartNormalProjectionCoclass_restrict] at hN₀
  exact hN₀.trans hN.symm

end HodgeLean.Adapters
