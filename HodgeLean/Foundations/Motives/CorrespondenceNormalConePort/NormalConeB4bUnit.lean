module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bClasses
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCodim
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bLine
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bFamilySupport
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4a

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

section
variable {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)}

theorem a3b4b_unitFibre_snd
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p)) :
    pullback.fst D.toLine (a3b2_point ℂ 1) ≫ D.toX ≫ pullback.fst p p ≫ p =
      pullback.snd D.toLine (a3b2_point ℂ 1) := by
  rw [D.w, pullback.condition_assoc, a3b4a_point_lineToBase, Category.comp_id]

end

theorem a3b4b_unitRestriction
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    [Smooth (D.toX ≫ pullback.fst p p ≫ p)] [Smooth D.toLine]
    (u v : Y) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation ℂ (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))
    (g : DI.M ⟶ D.M)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian_aux D)))ᶜ) (2 * (cV + cW)))
    (hβ' : a3b4_IsCycleClass (D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle f (a3b2_isNoetherian_aux D)) (cV + cW) β')
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (pullback.fst p p ≫ p))
      (a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance))ᶜ) (2 * (cV + cW)))
    (hβ : a3b4_IsCycleClass (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) (cV + cW) β)
    (A : Set (a3b4_an p))
    (hA : ∀ y : a3b4_an p, Point.underlying y ∈ closure {u} ∩ closure {v} → y ∈ A)
    (σ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ y) = y)
    (htσ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ y)) = 1) :
    ∃ h₁ h₂,
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap
          (TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
            (by rw [reassoc_of% hgX])) A
          (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian_aux D))) h₁) β' =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p)
          (by simp)) A
          (a3b4_cycleSupport (pullback.fst p p ≫ p)
            (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance)) h₂) β := by
  have := a3b2_isNoetherian_aux D

  have hcD : ∀ ξ ∈ (a3b3_imageCycle f (a3b2_isNoetherian_aux D)).support,
      ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    have hξ' := (a3b4b_imageCycle_support_of_isClosedImmersion f _ ξ).1
      (Set.mem_iUnion₂.2 ⟨ξ, hξ, subset_closure rfl⟩)
    exact a3b4b_family_coheight D u v DV f hX hL cV cW hcV hcW ξ hξ'

  obtain ⟨hS, hβ'₁⟩ := a3b4a_hypersurfaceGysin (q := D.toX ≫ pullback.fst p p ≫ p) D.toLine
    D.w.symm f hf DV.toLine hL (a3b2_flat DV) (cV + cW) hcD β' hβ' 1

  have := a3b2_unitFibre D
  have := a3b2_unitFibre DV
  have := a3b4a_fibre_isNoetherian D.toLine 1
  let φ := asIso (a3b2_unitFibreMap D)
  let j := a3b4a_fibreMap f D.toLine DV.toLine hL 1
  have hjφ : j ≫ φ.hom = a3b2_unitFibreMap DV ≫ (a3b3_productIdeal p u v).subschemeι := by
    simp only [φ, asIso_hom, a3b2_unitFibreMap, Category.assoc]
    rw [← hX]
    simp only [j, a3b4a_fibreMap, pullback.lift_fst_assoc, Category.assoc]
  have hcyc : a3b3_imageCycle (j ≫ φ.hom) inferInstance =
      a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance :=
    a3b4b_imageCycle_congr _ _ (by rw [hjφ, Scheme.Hom.ker_comp_of_isIso]) _
  obtain ⟨β₁, hβ₁, hβ₁eq⟩ := a3b4b_cycleClass_congr (pullback.fst p p ≫ p) _ _ hcyc
    (cV + cW) β hβ
  have hφ : φ.hom ≫ pullback.fst p p ≫ p =
      pullback.fst D.toLine (a3b2_point ℂ 1) ≫ D.toX ≫ pullback.fst p p ≫ p := by
    simp only [φ, asIso_hom, a3b2_unitFibreMap, Category.assoc]
  obtain ⟨hT, hβT⟩ := a3b4a_transport φ hφ j (cV + cW) β₁ hβ₁

  have : Smooth (pullback.fst D.toLine (a3b2_point ℂ 1) ≫ D.toX ≫ pullback.fst p p ≫ p) := by
    rw [← hφ]
    infer_instance
  have : IsClosedImmersion f := hf
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ pullback.fst D.toLine (a3b2_point ℂ 1)) := by
      simp only [j, a3b4a_fibreMap, pullback.lift_fst]
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion j (pullback.fst D.toLine (a3b2_point ℂ 1))
  have hc₁ : ∀ ξ ∈ (a3b3_imageCycle j inferInstance).support,
      ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    obtain ⟨m, rfl⟩ := (a3b4b_imageCycle_support_of_isClosedImmersion j _ ξ).1
      (Set.mem_iUnion₂.2 ⟨ξ, hξ, subset_closure rfl⟩)
    refine le_trans ?_ (a3b4b_coheight_iso φ (j m))
    have hP : φ.hom (j m) ∈ (a3b3_productIdeal p u v).support := by
      rw [← Scheme.Hom.comp_apply, hjφ, Scheme.Hom.comp_apply]
      exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
        (a3b3_productIdeal p u v)) _).1 ⟨_, rfl⟩
    have hP' := (a3b4b_mem_product_support u v _).1 hP
    exact a3b4b_coheight_product p u v cV cW hcV hcW _ hP'.1 hP'.2
  have E₁ := a3b4a_cycleClass_unique _ _ (cV + cW) hc₁ _ _ hβ'₁ hβT

  have hφinv : φ.inv ≫ pullback.fst D.toLine (a3b2_point ℂ 1) ≫ D.toX ≫ pullback.fst p p ≫ p =
      pullback.fst p p ≫ p := by
    rw [← hφ, Iso.inv_hom_id_assoc]
  let δc := a3b4_anMap (q := p) (q' := pullback.fst p p ≫ p) (pullback.diagonal p) (by simp)
  let τ : a3b4_an p ⟶ a3b4_an (pullback.fst D.toLine (a3b2_point ℂ 1) ≫ D.toX ≫
      pullback.fst p p ≫ p) := δc ≫ a3b4_anMap φ.inv hφinv
  have hτφ : τ ≫ a3b4_anMap (q' := pullback.fst p p ≫ p) φ.hom hφ = δc := by
    refine TopCat.ext fun y => ?_
    exact a3b4b_anMap_retract _ _ _ _ φ.inv_hom_id _
  have hpt : ∀ y : a3b4_an p,
      (TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
        (by rw [reassoc_of% hgX])) y =
      (τ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p)
        (pullback.fst D.toLine (a3b2_point ℂ 1)) rfl) y := by
    intro y
    apply Over.OverMorphism.ext
    change (σ y).left ≫ g = ((y.left ≫ pullback.diagonal p) ≫ φ.inv) ≫
      pullback.fst D.toLine (a3b2_point ℂ 1)
    have hy : y.left ≫ p = 𝟙 _ := Over.w y
    have hdiag : a3b4_anMap (q' := (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
        DI.toX rfl (σ y) = a3b4b_diagPoint p y := by
      rw [← a3b4b_eq_diagPoint (a3b4_anMap DI.toX rfl (σ y)),
        a3b4a_anMap_comp DI.toX ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p) rfl
          (by simp only [Category.assoc]) (by simp only [Category.assoc]), hσ y]
    have hdiag' : (σ y).left ≫ DI.toX = y.left ≫ (pullback.diagonal p).toImage :=
      congrArg (fun w => Over.Hom.left w) hdiag
    refine a3b4b_punctured_ext D _ _ (a3b4b_puncturedPoint ℂ 1 one_ne_zero) ?_ ?_ ?_
    · rw [Category.assoc, hgL, a3b4b_puncturedPoint_comp]
      have := a3b4b_linePoint_left
        (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ y))
      rw [htσ y] at this
      exact this
    · have e2 : φ.inv ≫ pullback.snd D.toLine (a3b2_point ℂ 1) = pullback.fst p p ≫ p := by
        rw [← a3b4b_unitFibre_snd D]
        exact hφinv
      simp only [Category.assoc, pullback.condition (f := D.toLine) (g := a3b2_point ℂ 1)]
      rw [reassoc_of% e2, pullback.diagonal_fst_assoc, reassoc_of% hy]
      exact (a3b4b_puncturedPoint_comp ℂ 1 one_ne_zero).symm
    · rw [Category.assoc, hgX, reassoc_of% hdiag', Category.assoc, Category.assoc]
      change y.left ≫ (pullback.diagonal p).toImage ≫ (pullback.diagonal p).imageι =
        y.left ≫ pullback.diagonal p ≫ φ.inv ≫ φ.hom
      rw [Scheme.Hom.toImage_imageι, Iso.inv_hom_id, Category.comp_id]
  have hF : TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
        (by rw [reassoc_of% hgX]) =
      τ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p)
        (pullback.fst D.toLine (a3b2_point ℂ 1)) rfl :=
    TopCat.ext hpt

  have h₁ : ∀ y, (TopCat.ofHom σ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
      (by rw [reassoc_of% hgX])) y ∈ a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
        (a3b3_imageCycle f (a3b2_isNoetherian_aux D)) → y ∈ A := fun y hy => by
    have := (a3b4b_centreFamily_support D u v DV f hf hX hL DI g hgX hgL
      (a3b2_isNoetherian_aux D) (σ y)).1 hy
    rw [hσ y] at this
    exact hA y this
  have hVW : ∀ y : a3b4_an p,
      Point.underlying (δc y) ∈ (a3b3_productIdeal p u v).support → y ∈ A := fun y hy =>
    hA y ((a3b4b_diagonal_mem_product u v _).1 hy)
  have h₂ : ∀ y, δc y ∈ a3b4_cycleSupport (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) → y ∈ A :=
    fun y hy => by
      have := (a3b4b_imageCycle_support_of_isClosedImmersion _ _ _).1 hy
      exact hVW y ((Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
        (a3b3_productIdeal p u v)) _).1 this)
  have hτ : ∀ y, τ y ∈ a3b4_cycleSupport
      (pullback.fst D.toLine (a3b2_point ℂ 1) ≫ D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle j inferInstance) → y ∈ A := fun y hy => by
    obtain ⟨m, hm⟩ := (a3b4b_imageCycle_support_of_isClosedImmersion _ _ _).1 hy
    apply hVW y
    have h1 : Point.underlying (δc y) = φ.hom (Point.underlying (τ y)) := by
      rw [← hτφ]
      rfl
    rw [h1, ← hm, ← Scheme.Hom.comp_apply, hjφ, Scheme.Hom.comp_apply]
    exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
      (a3b3_productIdeal p u v)) _).1 ⟨_, rfl⟩
  have hδ : ∀ y, δc y ∈ a3b4_cycleSupport (pullback.fst p p ≫ p)
      (a3b3_imageCycle (j ≫ φ.hom) inferInstance) → y ∈ A := by
    intro y hy
    apply hτ y
    apply hT
    rw [← hτφ] at hy
    exact hy
  refine ⟨h₁, h₂, ?_⟩
  rw [a3b4b_supportPairMap_congr _ _ hF A _ h₁ (fun y hy => h₁ y (by rw [hF]; exact hy)),
    a3b4b_supportPairMap_comp τ _ A _ _ hτ hS, relativeCohomologyMap_comp, LinearMap.comp_apply,
    E₁, ← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    ← a3b4b_supportPairMap_comp τ _ A _ _ hτ hT (fun y hy => hτ y (hT _ hy)),
    a3b4b_supportPairMap_congr _ _ hτφ A _ _ hδ]
  exact hβ₁eq _ δc A hδ h₂

end HodgeLean.Adapters
