module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bUnit
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bSupport
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bSection
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bFinite

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

universe u

theorem a3b4b_cone_coheight
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [IsIntegral Y]
    [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) U)
    (η : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (hη : a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{u})
          (a3b3_diagonalIdeal p) _) η ≠ 0) :
    ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight η := by
  obtain ⟨w, hwc, hw⟩ := a3b3_coneCycle_support D u v hpr DV f hf hX hL e he η hη
  obtain ⟨q, hq, -, hqflat⟩ := a3b3_normalBundle_isVectorBundle (k := k) p
  have hcw : Order.coheight ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) =
      ((cV + cW : ℕ) : ℕ∞) := by
    rw [hpr w hwc, hcV, hcW]
    push_cast
    rfl
  have hqη : q η ∈ closure {(ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w} := by
    have h1 : η ∈ closure {η} := subset_closure rfl
    rw [hw] at h1
    rw [(pullback.diagonal p).isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    have h2 : pullback.diagonal p (q η) = a3b3_normalBundleProj (pullback p p : Scheme.{u})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u})
          (a3b3_diagonalIdeal p)) η := by
      rw [← hq, Scheme.Hom.comp_apply]
    rw [Set.mem_preimage, h2]
    exact h1
  have hc : ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight (q η) := by
    rw [← hcw]
    exact Order.coheight_anti (Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hqη))
  obtain ⟨s, hs, hsl⟩ := Order.exists_series_of_le_coheight _ hc
  obtain ⟨η', -, hc'⟩ := a3b4b_coheight_lift q (Flat.generalizingMap q) (𝟙 _)
    Topology.IsEmbedding.id _ η s hs hsl
  exact le_trans le_self_add hc'

theorem a3b4b_zeroRestriction
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    [Smooth (D.toX ≫ pullback.fst p p ≫ p)] [Smooth D.toLine]
    [Smooth ((a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p)]
    (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation ℂ (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶ a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{0}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point ℂ 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point ℂ 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) U)
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))
    (g : DI.M ⟶ D.M)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) =
            a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫
      pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an ((a3b3_normalBundleProj (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian_aux D)))ᶜ) (2 * (cV + cW)))
    (hβ' : a3b4_IsCycleClass (D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle f (a3b2_isNoetherian_aux D)) (cV + cW) β')
    (β₀ : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an ((a3b3_normalBundleProj (pullback p p
        : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)))ᶜ)
      (2 * (cV + cW)))
    (hβ₀ : haveI := (a3b4b_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4b_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (cV + cW) β₀)
    (hthom : ∀ (s' : C(a3b4_an p, a3b4_an ((a3b3_normalBundleProj (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p))),
      (∀ y, a3b4_anMap (q' := p)
        (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
        (a3b4_tangentProj_comp p eT heT) (s' y) = y) →
      ∀ γ : AlgebraicCycle Y ℚ, (∀ y, γ y = a3b3_fullPreimageCoeff
        (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
        (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
          (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
            _)) (pullback.diagonal p y)) →
      ∃ h, a3b4_IsCycleClass p γ (cV + cW)
        (relativeCohomologyMap ℚ (2 * (cV + cW))
          (a3b4_supportPairMap (TopCat.ofHom s') _ _ h) β₀))
    (A : Set (a3b4_an p))
    (hA : ∀ y : a3b4_an p, Point.underlying y ∈ closure {u} ∩ closure {v} → y ∈ A)
    (σ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ y) = y)
    (htσ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ y)) = 0) :
    ∃ h₁ h₂,
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap
          (TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
            (by rw [reassoc_of% hgX])) A
          (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian_aux D))) h₁) β' =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (TopCat.ofHom s) A
          (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _))) h₂) β₀ := by
  have := a3b2_isNoetherian_aux D
  have := (a3b4b_normalBundle_finiteType (pullback p p : Scheme.{0})
    (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p))).1
  have := (a3b4b_normalBundle_finiteType (pullback p p : Scheme.{0})
    (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p))).2
  have := a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
    (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))

  have hcD : ∀ ξ ∈ (a3b3_imageCycle f (a3b2_isNoetherian_aux D)).support,
      ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    have hξ' := (a3b4b_imageCycle_support_of_isClosedImmersion f _ ξ).1
      (Set.mem_iUnion₂.2 ⟨ξ, hξ, subset_closure rfl⟩)
    exact a3b4b_family_coheight D u v DV f hX hL cV cW hcV hcW ξ hξ'
  obtain ⟨hS, hβ'₀⟩ := a3b4a_hypersurfaceGysin (q := D.toX ≫ pullback.fst p p ≫ p) D.toLine
    D.w.symm f hf DV.toLine hL (a3b2_flat DV) (cV + cW) hcD β' hβ' 0

  have := a3b3_zeroFibre_normalBundle D e he
  have hePi : e ≫ (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) =
            pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX :=
    a3b4b_coneEmbedding_proj D _ e he
  let φ := asIso e
  have hφ : φ.hom ≫ (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p =
      pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫ pullback.fst p p ≫ p := by
    change e ≫ _ = _
    rw [reassoc_of% hePi]
  have := a3b4a_fibre_isNoetherian D.toLine 0
  let j := a3b2_zeroFibreMap DV f hL
  obtain ⟨hT, hβT⟩ := a3b4a_transport φ hφ j (cV + cW) β₀ hβ₀

  have : Smooth (pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫ pullback.fst p p ≫ p) := by
    rw [← hφ]
    infer_instance
  have : IsClosedImmersion f := hf
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ pullback.fst D.toLine (a3b2_point ℂ 0)) := by
      simp only [j, a3b2_zeroFibreMap, pullback.lift_fst]
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion j (pullback.fst D.toLine (a3b2_point ℂ 0))
  have hcone : ∀ n ∈ Set.range (j ≫ e), ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight n := by
    intro n hn
    obtain ⟨η, hη, hnη⟩ := Set.mem_iUnion₂.1 ((a3b4b_imageCycle_support (j ≫ e)
      (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) _) n).2
      (Scheme.Hom.range_subset_ker_support _ hn))
    exact le_trans (a3b4b_cone_coheight D u v hpr cV cW hcV hcW DV f hf hX hL e he η hη)
      (Order.coheight_anti (Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hnη)))
  have hc₀ : ∀ ξ ∈ (a3b3_imageCycle j inferInstance).support,
      ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    obtain ⟨m, rfl⟩ := (a3b4b_imageCycle_support_of_isClosedImmersion j _ ξ).1
      (Set.mem_iUnion₂.2 ⟨ξ, hξ, subset_closure rfl⟩)
    exact le_trans (hcone _ ⟨m, rfl⟩) (a3b4b_coheight_iso φ (j m))
  have E₁ := a3b4a_cycleClass_unique _ _ (cV + cW) hc₀ _ _ hβ'₀ hβT

  have hσD : ∀ y, (σ y).left ≫ g ≫ D.toX = y.left ≫ pullback.diagonal p := by
    intro y
    have hdiag : a3b4_anMap (q' := (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
        DI.toX rfl (σ y) = a3b4b_diagPoint p y := by
      rw [← a3b4b_eq_diagPoint (a3b4_anMap DI.toX rfl (σ y)),
        a3b4a_anMap_comp DI.toX ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p) rfl
          (by simp only [Category.assoc]) (by simp only [Category.assoc]), hσ y]
    have hdiag' : (σ y).left ≫ DI.toX = y.left ≫ (pullback.diagonal p).toImage :=
      congrArg (fun w => Over.Hom.left w) hdiag
    rw [hgX, reassoc_of% hdiag']
    change y.left ≫ (pullback.diagonal p).toImage ≫ (pullback.diagonal p).imageι = _
    rw [Scheme.Hom.toImage_imageι]
  have hσL : ∀ y, ((σ y).left ≫ g) ≫ D.toLine = 𝟙 _ ≫ a3b2_point ℂ 0 := by
    intro y
    rw [Category.assoc, hgL, Category.id_comp]
    have := a3b4b_linePoint_left
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ y))
    rw [htσ y] at this
    exact this
  have hσp : ∀ y, (σ y).left ≫ g ≫ D.toX ≫ pullback.fst p p ≫ p = 𝟙 _ := by
    intro y
    rw [reassoc_of% hσD, pullback.diagonal_fst_assoc]
    exact Over.w y
  let τf : a3b4_an p → a3b4_an (pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫
      pullback.fst p p ≫ p) := fun y =>
    Over.homMk (pullback.lift ((σ y).left ≫ g) (𝟙 _) (hσL y)) (by
      simp only [Over.mk_hom]
      rw [pullback.lift_fst_assoc, Category.assoc]
      exact hσp y)
  have hτf : ∀ y, a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p)
      (pullback.fst D.toLine (a3b2_point ℂ 0)) rfl (τf y) =
      a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g (by rw [reassoc_of% hgX]) (σ y) := by
    intro y
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  have hemb : Topology.IsEmbedding (a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p)
      (pullback.fst D.toLine (a3b2_point ℂ 0)) rfl) :=
    have : IsClosedImmersion (Over.homMk (pullback.fst D.toLine (a3b2_point ℂ 0)) rfl :
        Over.mk (pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫ pullback.fst p p ≫ p) ⟶
          Over.mk (D.toX ≫ pullback.fst p p ≫ p)).left :=
      (inferInstance : IsClosedImmersion (pullback.fst D.toLine (a3b2_point ℂ 0)))
    ComplexPoint.isEmbedding_map_of_closedImmersion
      (Over.homMk (pullback.fst D.toLine (a3b2_point ℂ 0)) rfl :
        Over.mk (pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫ pullback.fst p p ≫ p) ⟶
          Over.mk (D.toX ≫ pullback.fst p p ≫ p))
  have hτc : Continuous τf := by
    rw [hemb.isInducing.continuous_iff]
    have : (a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p)
        (pullback.fst D.toLine (a3b2_point ℂ 0)) rfl) ∘ τf =
        (a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g (by rw [reassoc_of% hgX])) ∘ σ :=
      funext hτf
    rw [this]
    fun_prop
  let τ : a3b4_an p ⟶ a3b4_an (pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫
      pullback.fst p p ≫ p) := TopCat.ofHom ⟨τf, hτc⟩
  let s' : C(a3b4_an p, a3b4_an ((a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p)) :=
    (τ ≫ a3b4_anMap (q' := (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p) e hφ).hom
  have hs' : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s' y) = y := by
    intro y
    apply Over.OverMorphism.ext
    change ((τf y).left ≫ e) ≫ eT.inv ≫ a3b3_tangentBundleProj p _ = y.left
    rw [← cancel_mono (pullback.diagonal p)]
    have hπ : eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫
        pullback.diagonal p = (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal
            p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) := by
      rw [← heT, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [hπ, hePi]
    change (pullback.lift ((σ y).left ≫ g) (𝟙 _) (hσL y) ≫
      pullback.fst D.toLine (a3b2_point ℂ 0)) ≫ D.toX = _
    rw [pullback.lift_fst, Category.assoc, hσD]

  obtain ⟨-, γ, -, -, hγ, -⟩ := a3b3_coneCycle_zeroSectionGysin D u v hpr DV f hf hX hL e he
  obtain ⟨hs₁, hγs⟩ := hthom s hs γ hγ
  obtain ⟨hs₂, hγs'⟩ := hthom s' hs' γ hγ

  let z₀ := a3b4b_tangentZero p (a3b3_tangentDiagram_coequifibered p) ≫ eT.hom
  have hz₀ : z₀ ≫ (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) =
            pullback.diagonal p := by
    simp only [z₀, Category.assoc, heT]
    rw [reassoc_of% (a3b4b_tangentZero_proj p (a3b3_tangentDiagram_coequifibered p))]
  have key : ∀ ξ ∈ γ.support, ∃ w', w' ∈ closure {u} ∩ closure {v} ∧ ξ ∈ closure {w'} ∧
      Order.coheight w' = ((cV + cW : ℕ) : ℕ∞) := by
    intro ξ hξ
    rw [Function.mem_support, hγ] at hξ
    unfold a3b3_fullPreimageCoeff at hξ
    split_ifs at hξ with hex
    · obtain ⟨w, hwc, hw⟩ := a3b3_coneCycle_support D u v hpr DV f hf hX hL e he _ hξ
      refine ⟨(ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w, ?_, ?_, ?_⟩
      · have hsup : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w ∈
            ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).support : Set Y) :=
          (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι _) _).1 ⟨w, rfl⟩
        have hu' := Scheme.IdealSheafData.support_antitone le_sup_left hsup
        have hv' := Scheme.IdealSheafData.support_antitone le_sup_right hsup
        have hu'' := (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
          (ccm3_primeIdeal Y u)) _).2 hu'
        have hv'' := (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
          (ccm3_primeIdeal Y v)) _).2 hv'
        rw [a3b4b_range_primeIdeal] at hu'' hv''
        exact ⟨hu'', hv''⟩
      · have h2 : (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) (z₀
              ξ) = pullback.diagonal p ξ := by
          rw [← Scheme.Hom.comp_apply, hz₀]
        have h1 : z₀ ξ ∈ (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ⁻¹'
              closure {pullback.diagonal p ξ} := by
          rw [Set.mem_preimage, h2]
          exact subset_closure rfl
        rw [← hex.choose_spec, hw, Set.mem_preimage, h2] at h1
        rw [(pullback.diagonal p).isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
          Set.image_singleton]
        exact h1
      · rw [hpr w hwc, hcV, hcW]
        push_cast
        rfl
    · exact absurd rfl hξ
  have hcγ : ∀ ξ ∈ γ.support, ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    obtain ⟨w', -, hξw, hcw⟩ := key ξ hξ
    rw [← hcw]
    exact Order.coheight_anti (Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hξw))
  have E₂ := a3b4a_cycleClass_unique p γ (cV + cW) hcγ _ _ hγs hγs'

  have hγA : ∀ y : a3b4_an p, y ∈ a3b4_cycleSupport p γ → y ∈ A := by
    intro y hy
    obtain ⟨ξ, hξ, hyξ⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨w', hw', hξw, -⟩ := key ξ hξ
    apply hA y
    have hsub : closure {ξ} ⊆ closure {u} ∩ closure {v} := by
      refine closure_minimal (Set.singleton_subset_iff.2 ?_)
        (isClosed_closure.inter isClosed_closure)
      exact ⟨closure_minimal (Set.singleton_subset_iff.2 hw'.1) isClosed_closure hξw,
        closure_minimal (Set.singleton_subset_iff.2 hw'.2) isClosed_closure hξw⟩
    exact hsub hyξ
  have h₁ : ∀ y, (TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
      (by rw [reassoc_of% hgX])) y ∈ a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
        (a3b3_imageCycle f (a3b2_isNoetherian_aux D)) → y ∈ A := fun y hy => by
    have := (a3b4b_centreFamily_support D u v DV f hf hX hL DI g hgX hgL
      (a3b2_isNoetherian_aux D) (σ y)).1 hy
    rw [hσ y] at this
    exact hA y this
  have hτ : ∀ y, τ y ∈ a3b4_cycleSupport
      (pullback.fst D.toLine (a3b2_point ℂ 0) ≫ D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle j inferInstance) → y ∈ A := fun y hy => by
    obtain ⟨m, hm⟩ := (a3b4b_imageCycle_support_of_isClosedImmersion _ _ _).1 hy
    apply hγA y
    apply hs₂ y
    change Point.underlying (s' y) ∈ ⋃ ξ ∈ _, closure {ξ}
    rw [a3b4b_imageCycle_support]
    apply Scheme.Hom.range_subset_ker_support
    refine ⟨m, ?_⟩
    rw [Scheme.Hom.comp_apply, hm]
    rfl
  have hF : TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
        (by rw [reassoc_of% hgX]) =
      τ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p)
        (pullback.fst D.toLine (a3b2_point ℂ 0)) rfl :=
    TopCat.ext fun y => (hτf y).symm
  have hs'A : ∀ y, (TopCat.ofHom s') y ∈ a3b4_cycleSupport _
      (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) _)) →
        y ∈ A := fun y hy => hγA y (hs₂ y hy)
  have h₂ : ∀ y, (TopCat.ofHom s) y ∈ a3b4_cycleSupport _
      (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) _)) →
        y ∈ A := fun y hy => hγA y (hs₁ y hy)
  refine ⟨h₁, h₂, ?_⟩
  rw [a3b4b_supportPairMap_congr _ _ hF A _ h₁ (fun y hy => h₁ y (by rw [hF]; exact hy)),
    a3b4b_supportPairMap_comp τ _ A _ _ hτ hS, relativeCohomologyMap_comp, LinearMap.comp_apply]
  erw [E₁]
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    ← a3b4b_supportPairMap_comp τ _ A _ _ hτ hT hs'A]
  change relativeCohomologyMap ℚ (2 * (cV + cW)) (a3b4_supportPairMap (TopCat.ofHom s') A
    (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
      (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) _)))
    hs'A) β₀ = _
  rw [a3b4b_relativeCohomologyMap_factor (TopCat.ofHom s') A _ _ hγA hs₂,
    a3b4b_relativeCohomologyMap_factor (TopCat.ofHom s) A _ _ hγA hs₁, E₂]

end HodgeLean.Adapters
