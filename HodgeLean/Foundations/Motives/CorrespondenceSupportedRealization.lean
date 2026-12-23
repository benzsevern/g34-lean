module

public import HodgeLean.Adapters.NormalConeB4aClassMultiplicity
public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian11Orientation
public import HodgeLean.Adapters.KleimanProductChartClass
public import HodgeLean.Adapters.NormalConeB4aClassHolomorphicCharts

@[expose] public section

/-! # Comparing supported component classes with realization
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace
open HodgeLean.Adapters HodgeLean.RealDefs
open Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The analytic support of a prime cycle is its component support. -/
theorem prime_cycle_analytic_support
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) :
    a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) =
      cycleComponentSupport X x := by
  classical
  ext a
  simp [a3b4_cycleSupport, cycleComponentSupport,
    Function.locallyFinsuppWithin.support, Function.locallyFinsuppWithin.single_apply]

/-- A prime cycle has multiplicity one at every point of its analytic support. -/
theorem prime_cycle_analytic_multiplicity
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) (a : ComplexPoint X) (ha : a ∈ cycleComponentSupport X x) :
    a3b4_multiplicity X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) a = 1 := by
  rw [a3b4a_classMultiplicity_eq_component X.hom
    (Function.locallyFinsuppWithin.single x (1 : ℚ)) x]
  · simp
  · simp [Function.locallyFinsuppWithin.support]
  · exact ha
  · intro y hy hne
    simp [Function.locallyFinsuppWithin.support, hne] at hy

open scoped Manifold ContDiff in
/-- Analyticity in a local coordinate chart gives manifold analyticity. -/
theorem component_chart_contMDiffAt
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r c : ℕ) (e : OpenPartialHomeomorph (ComplexPoint X)
      ((Fin r → ℂ) × (Fin c → ℂ))) (a : ComplexPoint X)
    (he : AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e)
      (localChart X (dim X.left) a a)) :
    ContMDiffAt 𝓘(ℂ, Fin (dim X.left) → ℂ)
      𝓘(ℂ, (Fin r → ℂ) × (Fin c → ℂ)) ω e a := by
  let C := localChart X (dim X.left) a
  have hC : ContMDiffAt 𝓘(ℂ, Fin (dim X.left) → ℂ)
      𝓘(ℂ, Fin (dim X.left) → ℂ) ω C a :=
    (contMDiffOn_chart (I := 𝓘(ℂ, Fin (dim X.left) → ℂ)) (n := ω) (x := a)).contMDiffAt
      (C.open_source.mem_nhds (mem_localChart_source X (dim X.left) a))
  apply (he.contDiffAt.contMDiffAt.comp a hC).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds (mem_localChart_source X (dim X.left) a)] with y hy
  change e y = e (C.symm (C y))
  rw [C.left_inv hy]

/-- The supported component class has a normal coclass chart with holomorphic
coordinates on its entire source. -/
theorem component_class_holomorphic_normal_chart
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c)
    (a : ComplexPoint X) (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (haS : a ∈ cycleComponentSupport X x) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - c) → ℂ) × (Fin c → ℂ)))
      (hS : ∀ y ∈ e.source, y ∈ cycleComponentSupport X x ↔ (e y).2 = 0),
      a ∈ e.source ∧ a3b4_IsHolChart X.hom e ∧
      ∃ (W : Opens (ComplexPoint X)) (_haW : a ∈ W)
        (hWe : (W : Set (ComplexPoint X)) ⊆ e.source),
        relativeCohomologyMap ℚ (2 * c)
          (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
            (cycleComponentSupport X x))
          (supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
            (cycleComponentSupportedInjectiveClass X x hx)) =
        chartNormalProjectionCoclass (Fin (dim X.left - c) → ℂ) c e
          (cycleComponentSupport X x) hS W hWe := by
  obtain ⟨e, hS, hae, heA, _, V, haV, hVe, hclass⟩ :=
    hc9k_cc_componentClass_restrict_normalChart X c x hx a ha haS
  obtain ⟨U, hU, haU, hehol⟩ := a3b4a_classLocal_exists_holomorphic_restriction
    X (dim X.left) (dim X.left - c) c e a hae (component_chart_contMDiffAt X _ _ e a heA)
  let e' := e.restrOpen U hU
  let W : Opens (ComplexPoint X) := V ⊓ ⟨U, hU⟩
  have hWe : (W : Set (ComplexPoint X)) ⊆ e'.source := fun y hy => ⟨hVe hy.1, hy.2⟩
  have hS' : ∀ y ∈ e'.source, y ∈ cycleComponentSupport X x ↔ (e' y).2 = 0 :=
    fun y hy => hS y hy.1
  refine ⟨e', hS', ⟨hae, haU⟩, hehol, W, ⟨haV, haU⟩, hWe, ?_⟩
  have h := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap
      (show (W : Set (ComplexPoint X)) ⊆ V from fun _ hy => hy.1)
      (cycleComponentSupport X x))) hclass
  rw [chartNormalProjectionCoclass_restrict] at h
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp] at h
  have hcomp : neighborhoodSupportInclusionPairMap
      (show (W : Set (ComplexPoint X)) ⊆ V from fun _ hy => hy.1) (cycleComponentSupport X x) ≫
      neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set (ComplexPoint X)))
        (cycleComponentSupport X x) =
      neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (cycleComponentSupport X x) := rfl
  rw [hcomp] at h
  exact h

/-- Smooth-support germs determine the supported component class. -/
theorem component_class_eq_of_smooth_germs
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c)
    (β : RelativeCohomology ℚ
      (neighborhoodSupportComplementPair (Set.univ : Set (ComplexPoint X))
        (cycleComponentSupport X x)) (2 * c))
    (hβ : ∀ a ∈ cycleComponentSmoothSupportAmbientOpen X x,
      a ∈ cycleComponentSupport X x →
      supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
        (cycleComponentSupport X x) (2 * c) ⊤ a (by trivial) β =
      ccm5_supportGerm X (cycleComponentAnalyticClosedSupport X x) (2 * c) a
        (cycleComponentSupportedInjectiveClass X x hx)) :
    β = supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
      (cycleComponentSupportedInjectiveClass X x hx) := by
  let E := supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
  let u := E.symm β
  have hu : E u = β := E.apply_symm_apply β
  have heq : u = cycleComponentSupportedInjectiveClass X x hx := by
    apply (cycleComponentSupportedClassNormalizationIso X x hx).injective
    rw [cycleComponentSupportedClassNormalizationIso_eq_restrict,
      cycleComponentSupportedClassNormalizationIso_eq_restrict]
    apply TopCat.Presheaf.section_ext
    intro a ha
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    change supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (cycleComponentSupport X x) (2 * c) ⊤ a (by trivial) (E u) =
      ccm5_supportGerm X (cycleComponentAnalyticClosedSupport X x) (2 * c) a
        (cycleComponentSupportedInjectiveClass X x hx)
    rw [hu]
    by_cases haS : a ∈ cycleComponentSupport X x
    · exact hβ a ha haS
    · rw [supportRelativeCohomologyGerm_eq_zero_of_not_mem _ _ _
        (cycleComponentAnalyticClosedSupport X x).isClosed ⊤ a (by trivial) haS β]
      exact (supportRelativeCohomologyGerm_eq_zero_of_not_mem _ _ _
        (cycleComponentAnalyticClosedSupport X x).isClosed ⊤ a (by trivial) haS _).symm
  exact hu.symm.trans (congrArg E heq)

/-- Normal coclass restrictions identify the supported component class. -/
theorem component_class_eq_of_normalization
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c)
    (β : RelativeCohomology ℚ
      (neighborhoodSupportComplementPair (Set.univ : Set (ComplexPoint X))
        (cycleComponentSupport X x)) (2 * c))
    (hβ : ∀ (r : ℕ) (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin r → ℂ) × (Fin c → ℂ)))
      (hS : ∀ y ∈ e.source, y ∈ cycleComponentSupport X x ↔ (e y).2 = 0)
      (a : ComplexPoint X), a ∈ e.source → a ∈ cycleComponentSupport X x →
      a3b4_IsHolChart X.hom e →
      ∃ (V : Opens (ComplexPoint X)) (_haV : a ∈ V)
        (hVe : (V : Set (ComplexPoint X)) ⊆ e.source),
        relativeCohomologyMap ℚ (2 * c)
          (neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set (ComplexPoint X)))
            (cycleComponentSupport X x)) β =
        chartNormalProjectionCoclass (Fin r → ℂ) c e (cycleComponentSupport X x) hS V hVe) :
    β = supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
      (cycleComponentSupportedInjectiveClass X x hx) := by
  apply component_class_eq_of_smooth_germs X c x hx β
  intro a ha haS
  obtain ⟨e, hS, hae, hehol, W, haW, hWe, hclass⟩ :=
    component_class_holomorphic_normal_chart X c x hx a ha haS
  obtain ⟨V, haV, hVe, hnorm⟩ := hβ _ e hS a hae haS hehol
  have hWV : (W ⊓ V : Opens (ComplexPoint X)) ≤ W := inf_le_left
  have hVV : (W ⊓ V : Opens (ComplexPoint X)) ≤ V := inf_le_right
  have hnorm' := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap hVV (cycleComponentSupport X x))) hnorm
  have hclass' := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap hWV (cycleComponentSupport X x))) hclass
  rw [chartNormalProjectionCoclass_restrict] at hnorm' hclass'
  have heq := hnorm'.trans hclass'.symm
  have hcomp (A : Opens (ComplexPoint X)) (hA : W ⊓ V ≤ A) :
      neighborhoodSupportInclusionPairMap hA (cycleComponentSupport X x) ≫
        neighborhoodSupportInclusionPairMap (Set.subset_univ (A : Set (ComplexPoint X)))
          (cycleComponentSupport X x) =
      neighborhoodSupportInclusionPairMap
        (Set.subset_univ ((W ⊓ V : Opens (ComplexPoint X)) : Set (ComplexPoint X)))
        (cycleComponentSupport X x) := rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp V hVV,
    ← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp W hWV] at heq
  exact supportRelativeCohomologyGerm_eq_of_restrict_eq (TopCat.of (ComplexPoint X))
    (cycleComponentSupport X x) (2 * c) (U := ⊤) (V := ⊤) (W := W ⊓ V)
    (show W ⊓ V ≤ ⊤ from le_top) (show W ⊓ V ≤ ⊤ from le_top) a
    (show a ∈ (W ⊓ V : Opens (ComplexPoint X)) from ⟨haW, haV⟩) β
    (supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * c)
      (cycleComponentSupportedInjectiveClass X x hx)) heq

end HodgeLean.Foundations.Motives
