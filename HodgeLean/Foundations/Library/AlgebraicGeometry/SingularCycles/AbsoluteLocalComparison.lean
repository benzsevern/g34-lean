module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteNormalization
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteWeightedClass
public import HodgeLean.Adapters.NormalConeB4aClassRegularBoundaryCharts
public import HodgeLean.Adapters.NormalConeB4aClassUniqueBoundary

@[expose] public section

/-! # Local comparison of retained component classes
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.ComplexPoint
open TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped Classical
namespace AlgebraicGeometry.SingularCycles

set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => _root_.TopCat.Sheaf.supportH.{0, 0}

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
lemma enlargedClass_germ_zero
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (h : S ≤ T) (n : ℕ)
    (a : ComplexPoint X) (ha : a ∉ S)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) :
    ccm5_supportGerm X T n a (supportEnlarge X h n u) = 0 := by
  rw [ccm5_supportGerm_enlarge]
  let W : Opens (ComplexPoint X) := S.compl
  have haW : a ∈ W := ha
  have hW : W ≤ ⊤ := le_top
  rw [← supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) n hW a haW]
  have hcomp :
      neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from hW) (T : Set (ComplexPoint X)) ≫
        neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr h) =
      neighborhoodSupportEnlargePairMap (W : Set (ComplexPoint X))
        (SetLike.coe_subset_coe.mpr h) ≫
        neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
          (⊤ : Opens (ComplexPoint X)) from hW) (S : Set (ComplexPoint X)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp,
    relativeCohomologyMap_comp, LinearMap.comp_apply]
  let := neighborhoodSupportRelativeCohomology_subsingleton
    (TopCat.of (ComplexPoint X)) (S : Set (ComplexPoint X)) n W (fun _ hy => hy)
  have hz : relativeCohomologyMap ℚ n
      (neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from hW) (S : Set (ComplexPoint X)))
      (supportedSingularClass X S n u) = 0 := Subsingleton.elim _ _
  rw [hz, map_zero]
  simp only [supportRelativeCohomologyGerm, map_zero]

lemma supportedComparison_neighborhood (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (W : Set (ComplexPoint X))
    (u : H_[S]^n(X; ℚ)) :
    relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap W S)
      (ccm16_supportedComparison X S n u) =
      relativeCohomologyMap ℚ n
        (neighborhoodSupportInclusionPairMap (Set.subset_univ W) S)
        (supportedSingularClass X S n u) := by
  change relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap W S)
    (relativeCohomologyMap ℚ n (ccm16_fullPairIso _ _).hom _) = _
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma enlarge_germ_normalChart
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (hST : S ≤ T) (q : ℕ) (m : ℚ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : OpenPartialHomeomorph (ComplexPoint X) (E × (Fin q → ℂ)))
    (hd : ∀ y ∈ d.source, y ∈ S ↔ (d y).2 = 0)
    (U : Opens (ComplexPoint X))
    (hU : ∀ y ∈ U, y ∈ T ↔ y ∈ S)
    (W : Opens (ComplexPoint X)) (hW : (W : Set (ComplexPoint X)) ⊆ d.source)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) (2 * q))
    (hu : relativeCohomologyMap ℚ (2 * q)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (S : Set (ComplexPoint X))) (supportedSingularClass X S (2 * q) u) =
      m • chartNormalProjectionCoclass E q d (S : Set (ComplexPoint X)) hd W hW)
    (a : ComplexPoint X) (haW : a ∈ W) (haU : a ∈ U) :
    let e := d.restrOpen U U.isOpen
    let he : ∀ y ∈ e.source, y ∈ (T : Set (ComplexPoint X)) ↔ (e y).2 = 0 :=
      fun y hy => (hU y hy.2).trans (hd y hy.1)
    ccm5_supportGerm X T (2 * q) a (supportEnlarge X hST (2 * q) u) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (T : Set (ComplexPoint X)) (2 * q) ⟨e.source, e.open_source⟩ a ⟨hW haW, haU⟩
      (m • chartNormalProjectionCoclass E q e (T : Set (ComplexPoint X)) he e.source (le_refl _)) := by
  let e := d.restrOpen U U.isOpen
  have he : ∀ y ∈ e.source, y ∈ (T : Set (ComplexPoint X)) ↔ (e y).2 = 0 :=
    fun y hy => (hU y hy.2).trans (hd y hy.1)
  change ccm5_supportGerm X T (2 * q) a (supportEnlarge X hST (2 * q) u) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (T : Set (ComplexPoint X)) (2 * q) ⟨e.source, e.open_source⟩ a ⟨hW haW, haU⟩
      (m • chartNormalProjectionCoclass E q e (T : Set (ComplexPoint X)) he e.source (le_refl _))
  let V : Opens (ComplexPoint X) := W ⊓ U
  have haV : a ∈ V := ⟨haW, haU⟩
  have hVW : (V : Set (ComplexPoint X)) ⊆ W := fun _ h => h.1
  have hVe : (V : Set (ComplexPoint X)) ⊆ (d.restrOpen U U.isOpen).source :=
    fun y hy => ⟨hW hy.1, hy.2⟩
  rw [← ccm5_supportGerm_restriction X T V (2 * q) a haV]
  rw [← supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) (2 * q) (U := V)
    (V := ⟨(d.restrOpen U U.isOpen).source, (d.restrOpen U U.isOpen).open_source⟩) hVe a haV]
  congr 1
  rw [supportedSingularClass_restrict]
  have hc : neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set (ComplexPoint X)))
      (T : Set (ComplexPoint X)) ≫ neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr hST) =
    neighborhoodSupportEnlargePairMap (V : Set (ComplexPoint X)) (SetLike.coe_subset_coe.mpr hST) ≫
      neighborhoodSupportInclusionPairMap hVW (S : Set (ComplexPoint X)) ≫
      neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (S : Set (ComplexPoint X)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  erw [hc]
  rw [relativeCohomologyMap_comp, LinearMap.comp_apply, relativeCohomologyMap_comp,
    LinearMap.comp_apply]
  have huv := congrArg (relativeCohomologyMap ℚ (2 * q)
    (neighborhoodSupportInclusionPairMap hVW S)) hu
  rw [map_smul] at huv
  have huv' := huv.trans (congrArg (m • ·)
    (chartNormalProjectionCoclass_restrict E q d S hd hVW hW))
  have hen := congrArg (relativeCohomologyMap ℚ (2 * q)
    (neighborhoodSupportEnlargePairMap (V : Set (ComplexPoint X))
      (SetLike.coe_subset_coe.mpr hST))) huv'
  have hp := absolute_chartNormalProjectionCoclass_pullback E E q e d
    (T : Set (ComplexPoint X)) (S : Set (ComplexPoint X)) he hd V V hVe (hVW.trans hW)
    (neighborhoodSupportEnlargePairMap (V : Set (ComplexPoint X))
      (SetLike.coe_subset_coe.mpr hST)) (fun _ => rfl)
  rw [map_smul, hp] at hen
  have hrest : relativeCohomologyMap ℚ (2 * q)
      (neighborhoodSupportInclusionPairMap hVe T)
      (m • chartNormalProjectionCoclass E q e T he e.source (le_refl _)) =
      m • chartNormalProjectionCoclass E q e T he V hVe := by
    rw [map_smul]
    exact congrArg (m • ·) (chartNormalProjectionCoclass_restrict E q e T he hVe (le_refl _))
  exact hen.trans hrest.symm



lemma normalized_component_germ
    (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k)
    (c : CohomologyWithSupport ℚ (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom (collectedCycle b)) (2 * k))
    (hc : a3b4_IsCycleClass X.hom (collectedCycle b) k c)
    (ξ : b.support) (a : ComplexPoint X)
    (haξ : a ∈ cycleComponentSupport X ξ)
    (hreg : a ∈ cycleComponentSmoothSupportAmbientOpen X ξ)
    (hother : ∀ η ∈ (collectedCycle b).support, η ≠ ξ →
      a.underlying ∉ closure ({η} : Set X.left)) :
    supportRelativeCohomologyGerm (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom (collectedCycle b)) (2 * k) ⊤ a (by trivial)
      (relativeCohomologyMap ℚ (2 * k)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom (collectedCycle b))) c) =
    ccm5_supportGerm X (absoluteClosedSupport X b) (2 * k) a
      (b ξ • supportEnlarge X (component_le_absoluteClosedSupport X b ξ) (2 * k)
        (cycleComponentSupportedInjectiveClass X ξ (hb ξ ξ.2))) := by
  have hξ : (ξ : X.left) ∈ (collectedCycle b).support :=
    (boundary_collected_support b ξ).mpr ξ.2
  have haS : a ∈ a3b4_cycleSupport X.hom (collectedCycle b) :=
    Set.mem_iUnion₂.mpr ⟨ξ, hξ, haξ⟩
  obtain ⟨e, he, hae, hehol, W, haW, hWe, hW⟩ :=
    componentClass_holomorphic_normalChart X k ξ (hb ξ ξ.2) a hreg haξ
  obtain ⟨U₀, _, haU, hU⟩ := a3b4a_classSupport_local_eq_component
    X.hom (collectedCycle b) ξ hξ a hother ⊤ (by trivial)
  let U : Opens (ComplexPoint X) := U₀
  let d := e.restrOpen U U.isOpen
  have hd : ∀ y ∈ d.source, y ∈ a3b4_cycleSupport X.hom (collectedCycle b) ↔
      (d y).2 = 0 := fun y hy => (hU y hy.2).trans (he y hy.1)
  have hdSource : d.source ⊆ e.source := fun _ h => h.1
  have hdhol : a3b4_IsHolChart X.hom d := by
    constructor
    · intro j
      exact HodgeLean.Foundations.Analytic.anrem_isHolFun_restrict
        (HodgeLean.Foundations.Analytic.f4_analytification X) hdSource (hehol.1 j)
    · intro j
      exact HodgeLean.Foundations.Analytic.anrem_isHolFun_restrict
        (HodgeLean.Foundations.Analytic.f4_analytification X) hdSource (hehol.2 j)
  have hm : a3b4_multiplicity X.hom (collectedCycle b) a = b ξ :=
    (a3b4a_classMultiplicity_eq_component X.hom (collectedCycle b) ξ hξ a haξ hother).trans
      (boundary_collected_apply b ξ)
  obtain ⟨N, hN, hNo, haN, hn⟩ := hc (dim X.left - k) d hd a ⟨hae, haU⟩ haS hdhol
  have hg : supportRelativeCohomologyGerm (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom (collectedCycle b)) (2 * k) ⊤ a (by trivial)
      (relativeCohomologyMap ℚ (2 * k)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport X.hom (collectedCycle b))) c) =
      supportRelativeCohomologyGerm (a3b4_an X.hom)
        (a3b4_cycleSupport X.hom (collectedCycle b)) (2 * k)
        ⟨d.source, d.open_source⟩ a ⟨hae, haU⟩
        (b ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k d
          (a3b4_cycleSupport X.hom (collectedCycle b)) hd d.source (le_refl _)) := by
    refine supportRelativeCohomologyGerm_eq_of_restrict_eq (a3b4_an X.hom)
      (a3b4_cycleSupport X.hom (collectedCycle b)) (2 * k)
      (U := ⊤) (V := ⟨d.source, d.open_source⟩) (W := ⟨N, hNo⟩)
      le_top hN a haN _ _ ?_
    rw [hm] at hn
    have hright : relativeCohomologyMap ℚ (2 * k)
        (neighborhoodSupportInclusionPairMap hN (a3b4_cycleSupport X.hom (collectedCycle b)))
        (b ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k d
          (a3b4_cycleSupport X.hom (collectedCycle b)) hd d.source (le_refl _)) =
        b ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k d
          (a3b4_cycleSupport X.hom (collectedCycle b)) hd N hN := by
      rw [map_smul]
      exact congrArg (b ξ • ·) (chartNormalProjectionCoclass_restrict
        (Fin (dim X.left - k) → ℂ) k d (a3b4_cycleSupport X.hom (collectedCycle b))
        hd hN (le_refl _))
    exact (a3b4a_classLocal_restriction_comp
      (a3b4_cycleSupport X.hom (collectedCycle b)) (Set.subset_univ N) (2 * k) c).trans
      (hn.trans hright.symm)
  have hu : relativeCohomologyMap ℚ (2 * k)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (cycleComponentSupport X ξ))
      (supportedSingularClass X (cycleComponentAnalyticClosedSupport X ξ) (2 * k)
        (b ξ • cycleComponentSupportedInjectiveClass X ξ (hb ξ ξ.2))) =
      b ξ • chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k e
        (cycleComponentSupport X ξ) he W hWe := by
    rw [map_rat_smul, map_smul, hW]
  have hen := enlarge_germ_normalChart X (component_le_absoluteClosedSupport X b ξ)
    k (b ξ) (Fin (dim X.left - k) → ℂ) e he U hU W hWe
    (b ξ • cycleComponentSupportedInjectiveClass X ξ (hb ξ ξ.2)) hu a haW haU
  rw [map_rat_smul] at hen
  exact hg.trans hen.symm

end AlgebraicGeometry.SingularCycles
