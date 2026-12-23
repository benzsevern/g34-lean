module

public import HodgeLean.Foundations.Motives.CorrespondenceChartModelPointSupport
public import HodgeLean.Adapters.NormalConeB4aGysinTransverseDisk
public import HodgeLean.Adapters.NormalConeB4aGysinFiniteSupport

@[expose] public section

/-! # Actual transverse point representatives from arbitrary charted sources -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A transverse chart parametrization gives an actual finite-supported
source class with its exact chart orientation and its original ambient
normal-cycle image.
Source: Hatcher, Algebraic Topology, excision; Fulton, Intersection Theory, §7.1. -/
theorem manifold_transverse_point_normalCycle
    {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    {γ : AlgebraicCycle Z ℚ} {c : ℕ}
    {M : Type} [TopologicalSpace M] [T1Space M]
    (F : C(M, ComplexPoint (Over.mk q))) (S : Finset M)
    (hS : ∀ y, F y ∈ a3b4_cycleSupport q γ ↔ y ∈ S)
    (x : S) (l : OpenPartialHomeomorph M (Fin c → ℂ)) (hx : x.1 ∈ l.source)
    (C : A3b4aGysinNormalChart q γ c) (hC : F x.1 = C.point)
    (A : Matrix (Fin c) (Fin c) ℂ) (hA : A.det ≠ 0)
    (hderiv : HasFDerivAt
      (fun v => (C.chart (F (chartModelEmbedding c l x.1 hx v))).2)
      (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) :
    ∃ z : RelativeHomology ℚ (TopPair.ofSubset (X := TopCat.of M) (S : Set M)ᶜ) (2 * c),
      relativeHomologyMap ℚ (2 * c)
        (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr x.2)) z =
          localClassOfChart c l x.1 hx ∧
      (∀ y : S, y ≠ x → relativeHomologyMap ℚ (2 * c)
        (supportInclusionPairMap (TopCat.of M) (Set.singleton_subset_iff.mpr y.2)) z = 0) ∧
      relativeHomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (TopCat.ofHom F) (S : Set M) (a3b4_cycleSupport q γ)
          (fun y hy => (hS y).mp hy)) z = a3b4a_gysin_normalCycle C := by
  classical
  let g := F.comp (chartModelContinuousMap c l x.1 hx)
  have hg0 : g 0 = C.point := by
    change F (chartModelEmbedding c l x.1 hx 0) = C.point
    rw [chartModelEmbedding_zero]
    exact hC
  obtain ⟨V, hVU, hVo, h0V, hVS, hmap⟩ := a3b4a_gysin_transverse_disk_normalClass
    C.chart _ C.support_eq C.point C.mem_source C.mem_support Set.univ isOpen_univ
    (Set.mem_univ _) g g.continuous.continuousOn hg0 A hA hderiv
  obtain ⟨v, hv⟩ := (neighborhoodPointComplement_relativeHomologyMap_bijective
    V 0 hVo h0V (2 * c)).2 (standardComplexLocalClass ℚ c)
  let t : TopCat.of V ⟶ TopCat.of M := TopCat.ofHom
    ⟨fun u => chartModelEmbedding c l x.1 hx u.1,
      (chartModelContinuousMap c l x.1 hx).continuous.comp continuous_subtype_val⟩
  have hsingle : ∀ u : V, t u ∈ S → u.1 = 0 := by
    intro u hu
    exact hVS u ((hS (t u)).mpr hu)
  let H := a3b4_supportPairMap t {u : V | u.1 = 0} (S : Set M) hsingle
  let G := a3b4_supportPairMap (TopCat.ofHom F) (S : Set M) (a3b4_cycleSupport q γ)
    (fun y hy => (hS y).mp hy)
  refine ⟨relativeHomologyMap ℚ (2 * c) H v, ?_, ?_, ?_⟩
  · have heq : H ≫ supportInclusionPairMap (TopCat.of M)
        (Set.singleton_subset_iff.mpr x.2) =
        neighborhoodPointComplementPairMap V 0 ≫ chartModelEmbeddingPair c l x.1 hx := by
      apply MorphismProperty.Arrow.Hom.ext <;> ext u <;> rfl
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, heq,
      relativeHomologyMap_comp, LinearMap.comp_apply]
    exact congrArg (fun z => relativeHomologyMap ℚ (2 * c) (chartModelEmbeddingPair c l x.1 hx) z) hv
  · intro y hyx
    have hmiss : ∀ u : V, t u ∉ ({y.1} : Set M) := by
      intro u hu
      have huy : t u = y.1 := hu
      have hu0 := hsingle u (huy ▸ y.2)
      apply hyx
      apply Subtype.ext
      calc
        y.1 = t u := huy.symm
        _ = x.1 := by change chartModelEmbedding c l x.1 hx u.1 = x.1; rw [hu0, chartModelEmbedding_zero]
    let K := a3b4_supportPairMap t {u : V | u.1 = 0} ({y.1} : Set M)
      (fun u hu => (hmiss u hu).elim)
    have heq : H ≫ supportInclusionPairMap (TopCat.of M)
        (Set.singleton_subset_iff.mpr y.2) = K := by
      apply MorphismProperty.Arrow.Hom.ext <;> ext u <;> rfl
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, heq]
    have hz := a3b4a_gysin_homologyMap_zero_of_avoids_support t
      {u : V | u.1 = 0} ({y.1} : Set M) (fun u hu => (hmiss u hu).elim) hmiss (2 * c)
    change relativeHomologyMap ℚ (2 * c) K v = 0
    rw [hz]
    rfl
  · have heq : H ≫ G = a3b4_supportPairMap
        (TopCat.ofHom ⟨fun u : V => g u.1, (g.continuous.continuousOn.mono hVU).domRestrict⟩)
        {u : V | u.1 = 0} (a3b4_cycleSupport q γ) hVS := by
      apply MorphismProperty.Arrow.Hom.ext <;> ext u <;> rfl
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, heq]
    exact hmap v hv

end HodgeLean.Foundations.Motives
