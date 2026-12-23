module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCycles

@[expose] public section

/-! # Normal coclasses under enlargement of supports
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Enlarging a support preserves its chart normal coclass whenever both
supports have the same zero normal coordinates in the chart. -/
theorem normal_coclass_enlarge
    {M : Type} [TopologicalSpace M]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (S T : Set M) (hST : S ⊆ T)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ e.source, y ∈ T ↔ (e y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source) :
    relativeCohomologyMap ℚ (2 * c) (neighborhoodSupportEnlargePairMap W hST)
      (chartNormalProjectionCoclass E c e S hS W hW) =
      chartNormalProjectionCoclass E c e T hT W hW := by
  unfold chartNormalProjectionCoclass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  have hc : neighborhoodSupportEnlargePairMap W hST ≫
      chartNormalProjectionPair E c e S hS W hW =
      chartNormalProjectionPair E c e T hT W hW := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [hc]

/-- A chart normalization persists on an open where a larger support agrees
with the original support. -/
theorem chart_normalization_enlarge_on_open
    {M : Type} [TopologicalSpace M]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (S T : Set M) (hST : S ⊆ T)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U W : TopologicalSpace.Opens M) (hU : ∀ y ∈ U, y ∈ T ↔ y ∈ S)
    (hW : (W : Set M) ⊆ e.source) (m : ℚ)
    (u : RelativeCohomology ℚ (neighborhoodSupportComplementPair (W : Set M) S) (2 * c))
    (hu : u = m • chartNormalProjectionCoclass E c e S hS W hW) :
    let d := e.restrOpen U U.isOpen
    let V : TopologicalSpace.Opens M := W ⊓ U
    let hV : (V : Set M) ⊆ d.source := fun y hy => ⟨hW hy.1, hy.2⟩
    let hT : ∀ y ∈ d.source, y ∈ T ↔ (d y).2 = 0 :=
      fun y hy => (hU y hy.2).trans (hS y hy.1)
    relativeCohomologyMap ℚ (2 * c) (neighborhoodSupportEnlargePairMap (V : Set M) hST)
      (relativeCohomologyMap ℚ (2 * c)
        (neighborhoodSupportInclusionPairMap (show (V : Set M) ⊆ W from fun _ hy => hy.1) S) u) =
      m • chartNormalProjectionCoclass E c d T hT V hV := by
  dsimp only
  rw [hu, map_smul, chartNormalProjectionCoclass_restrict, map_smul]
  congr 1
  exact normal_coclass_enlarge E c (e.restrOpen U U.isOpen) S T hST
    (fun y hy => hS y hy.1) (fun y hy => (hU y hy.2).trans (hS y hy.1))
    (W ⊓ U : TopologicalSpace.Opens M) (fun y hy => ⟨hW hy.1, hy.2⟩)

/-- Restriction of an enlarged ambient class retains its local chart normalization. -/
theorem ambient_chart_normalization_enlarge_on_open
    {M : Type} [TopologicalSpace M]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (S T : Set M) (hST : S ⊆ T)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U W : TopologicalSpace.Opens M) (hU : ∀ y ∈ U, y ∈ T ↔ y ∈ S)
    (hW : (W : Set M) ⊆ e.source) (m : ℚ)
    (u : RelativeCohomology ℚ (neighborhoodSupportComplementPair (Set.univ : Set M) S) (2 * c))
    (hu : relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set M)) S) u =
        m • chartNormalProjectionCoclass E c e S hS W hW) :
    let d := e.restrOpen U U.isOpen
    let V : TopologicalSpace.Opens M := W ⊓ U
    let hV : (V : Set M) ⊆ d.source := fun y hy => ⟨hW hy.1, hy.2⟩
    let hT : ∀ y ∈ d.source, y ∈ T ↔ (d y).2 = 0 :=
      fun y hy => (hU y hy.2).trans (hS y hy.1)
    relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set M)) T)
      (relativeCohomologyMap ℚ (2 * c) (neighborhoodSupportEnlargePairMap Set.univ hST) u) =
      m • chartNormalProjectionCoclass E c d T hT V hV := by
  dsimp only
  have hc : neighborhoodSupportInclusionPairMap
      (Set.subset_univ ((W ⊓ U : TopologicalSpace.Opens M) : Set M)) T ≫
      neighborhoodSupportEnlargePairMap Set.univ hST =
    neighborhoodSupportEnlargePairMap ((W ⊓ U : TopologicalSpace.Opens M) : Set M) hST ≫
      neighborhoodSupportInclusionPairMap
        (show ((W ⊓ U : TopologicalSpace.Opens M) : Set M) ⊆ W from fun _ hy => hy.1) S ≫
      neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set M)) S := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hc,
    relativeCohomologyMap_comp, LinearMap.comp_apply, relativeCohomologyMap_comp,
    LinearMap.comp_apply]
  exact chart_normalization_enlarge_on_open E c e S T hST hS U W hU hW m _ hu

/-- A local normalization determines the germ as a weighted chart normal class. -/
theorem germ_eq_chart_normal_germ
    (M : TopCat) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S : Set M)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (V : TopologicalSpace.Opens M) (hV : (V : Set M) ⊆ e.source)
    (a : M) (ha : a ∈ V) (m : ℚ)
    (β : RelativeCohomology ℚ (neighborhoodSupportComplementPair Set.univ S) (2 * c))
    (hβ : relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set M)) S) β =
        m • chartNormalProjectionCoclass E c e S hS V hV) :
    supportRelativeCohomologyGerm M S (2 * c) ⊤ a (by trivial) β =
      supportRelativeCohomologyGerm M S (2 * c) ⟨e.source, e.open_source⟩ a (hV ha)
        (m • chartNormalProjectionCoclass E c e S hS e.source (Set.Subset.refl _)) := by
  apply supportRelativeCohomologyGerm_eq_of_restrict_eq M S (2 * c)
    (U := ⊤) (V := ⟨e.source, e.open_source⟩) (W := V)
    (show V ≤ ⊤ from le_top) hV a ha
  rw [map_smul]
  have hr := chartNormalProjectionCoclass_restrict E c e S hS hV (Set.Subset.refl e.source)
  exact hβ.trans (congrArg (fun v => m • v) hr).symm

end HodgeLean.Foundations.Motives
