module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bHomotopy
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bPunctured
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bImage

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

theorem a3b4b_diagonal_mem_product {k : Type} [Field k] {Y : Scheme.{0}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (u v x : Y) :
    pullback.diagonal p x ∈ (a3b3_productIdeal p u v).support ↔
      x ∈ closure {u} ∩ closure {v} := by
  have hfst : pullback.fst p p (pullback.diagonal p x) = x := by
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
    rfl
  have hsnd : pullback.snd p p (pullback.diagonal p x) = x := by
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
    rfl
  simp only [a3b3_productIdeal, Scheme.IdealSheafData.support_sup,
    Scheme.IdealSheafData.support_comap]
  change pullback.fst p p (pullback.diagonal p x) ∈ ((ccm3_primeIdeal Y u).support : Set Y) ∧
    pullback.snd p p (pullback.diagonal p x) ∈ ((ccm3_primeIdeal Y v).support : Set Y) ↔ _
  rw [hfst, hsnd, ccm3_primeIdeal, ccm3_primeIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

section
variable {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)}

def a3b4b_centreLift [LocallyOfFiniteType p]
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))
    (y : a3b4_an p) (τ : ℂ) :
    a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p) :=
  Over.homMk ((a3b4a_isPullback_of_affineOpens _ _ _ _ DI.w
      (a3b4a_centreFamily_isPullback_chart (a3b3_diagonalIdeal p) DI)).lift
      (a3b4b_diagPoint p y).left (a3b2_point ℂ τ) (by
        rw [a3b4a_point_lineToBase]
        exact Over.w (a3b4b_diagPoint p y))) (by
    simp only [Over.mk_hom]
    rw [IsPullback.lift_fst_assoc]
    exact Over.w (a3b4b_diagPoint p y))

theorem a3b4b_centreLift_toX [LocallyOfFiniteType p]
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))
    (y : a3b4_an p) (τ : ℂ) :
    (a3b4b_centreLift DI y τ).left ≫ DI.toX = (a3b4b_diagPoint p y).left :=
  IsPullback.lift_fst _ _ _ _

theorem a3b4b_centreLift_toLine [LocallyOfFiniteType p]
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))
    (y : a3b4_an p) (τ : ℂ) :
    (a3b4b_centreLift DI y τ).left ≫ DI.toLine = a3b2_point ℂ τ :=
  IsPullback.lift_snd _ _ _ _

theorem a3b4b_centreLift_eq [LocallyOfFiniteType p]
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))
    (y : a3b4_an p) (τ : ℂ) :
    a3b4b_centreLift DI y τ = (a3b4b_centrePsi DI).symm (a3b4b_diagPoint p y, τ) := by
  rw [Homeomorph.eq_symm_apply, a3b4b_centrePsi_apply]
  refine Prod.ext ?_ ?_
  · apply Over.OverMorphism.ext
    exact a3b4b_centreLift_toX DI y τ
  · let pt : a3b4_an (𝟙 (Spec (CommRingCat.of ℂ))) := 𝟙 _
    have : a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (a3b4b_centreLift DI y τ) =
        a3b4_anMap (q' := a3b2_lineToBase ℂ) (a3b2_point ℂ τ) (a3b4a_point_lineToBase τ) pt := by
      apply Over.OverMorphism.ext
      change (a3b4b_centreLift DI y τ).left ≫ DI.toLine = 𝟙 _ ≫ a3b2_point ℂ τ
      rw [a3b4b_centreLift_toLine, Category.id_comp]
    change a3b4a_lineCoord _ = τ
    rw [this, a3b4a_lineCoord_point]

end

theorem a3b4b_centreFamily_support
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [LocallyOfFiniteType p]
    [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y)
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
    (hDN : IsNoetherian D.M) :
    ∀ z : a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p),
      a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
          (by rw [reassoc_of% hgX]) z ∈
        a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p) (a3b3_imageCycle f hDN) ↔
      Point.underlying (a3b4_anMap (q' := p)
          (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
          (by simp only [Category.assoc]) z) ∈ closure {u} ∩ closure {v} := by
  intro z
  have hS : ∀ w : a3b4_an (D.toX ≫ pullback.fst p p ≫ p),
      w ∈ a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p) (a3b3_imageCycle f hDN) ↔
        Point.underlying w ∈ Set.range f := fun w =>
    a3b4b_imageCycle_support_of_isClosedImmersion f hDN _
  rw [hS]
  constructor
  · rintro ⟨m₀, hm₀⟩
    have hP1 : D.toX (f m₀) = (a3b3_productIdeal p u v).subschemeι (DV.toX m₀) := by
      rw [← Scheme.Hom.comp_apply, hX, Scheme.Hom.comp_apply]
    have hP2 : D.toX (f m₀) = (a3b3_diagonalIdeal p).subschemeι (DI.toX (Point.underlying z)) := by
      rw [hm₀]
      change D.toX (g (Point.underlying z)) = _
      rw [← Scheme.Hom.comp_apply, hgX, Scheme.Hom.comp_apply]
    obtain ⟨y₀, hy₀⟩ : D.toX (f m₀) ∈ Set.range (pullback.diagonal p) := by
      rw [← (pullback.diagonal p).isClosedEmbedding.isClosed_range.closure_eq,
        ← Scheme.Hom.support_ker, hP2]
      exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι (a3b3_diagonalIdeal p)) _).1
        ⟨_, rfl⟩
    have hx₀ : Point.underlying (a3b4_anMap (q' := p)
        (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
        (by simp only [Category.assoc]) z) = y₀ := by
      change (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
        (Point.underlying z) = y₀
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hP2, ← hy₀, ← Scheme.Hom.comp_apply,
        pullback.diagonal_fst]
      rfl
    rw [hx₀, ← a3b4b_diagonal_mem_product (p := p), hy₀, hP1]
    exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι (a3b3_productIdeal p u v)) _).1
      ⟨_, rfl⟩
  · intro hx
    set x := a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) z with hxdef
    have hz := a3b4b_centrePsi_eq DI z x (a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm z)) rfl rfl

    let δc := a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p) (by simp) x
    obtain ⟨κ, hκ⟩ : δc ∈ Set.range (Point.map (Over.homMk (a3b3_productIdeal p u v).subschemeι
        rfl : Over.mk ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p) ⟶
          Over.mk (pullback.fst p p ≫ p))) := by
      have : LocallyOfFiniteType
          (Over.mk ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)).hom :=
        (inferInstance : LocallyOfFiniteType
          ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p))
      have : LocallyOfFiniteType (Over.mk (pullback.fst p p ≫ p)).hom :=
        (inferInstance : LocallyOfFiniteType (pullback.fst p p ≫ p))
      have : IsImmersion (Over.homMk (a3b3_productIdeal p u v).subschemeι rfl :
          Over.mk ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p) ⟶
            Over.mk (pullback.fst p p ≫ p)).left :=
        (inferInstance : IsImmersion (a3b3_productIdeal p u v).subschemeι)
      rw [ComplexPoint.range_map_of_isImmersion]
      exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
        (a3b3_productIdeal p u v)) _).2 ((a3b4b_diagonal_mem_product u v _).2 hx)
    have hκ' : κ.left ≫ (a3b3_productIdeal p u v).subschemeι = x.left ≫ pullback.diagonal p :=
      congrArg (fun w => Over.Hom.left w) hκ

    let S : Set (a3b4_an (D.toX ≫ pullback.fst p p ≫ p)) := Point.underlying ⁻¹' Set.range f
    have hSc : IsClosed S := hf.isClosedEmbedding.isClosed_range.preimage
      (ComplexPoint.continuous_underlying_to_zariski _)
    let φ : ℂ → a3b4_an (D.toX ≫ pullback.fst p p ≫ p) := fun τ =>
      a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g (by rw [reassoc_of% hgX])
        ((a3b4b_centrePsi DI).symm (a3b4b_diagPoint p x, τ))
    have hφ : Continuous φ := by fun_prop
    have hφS : ∀ τ ≠ (0 : ℂ), φ τ ∈ S := by
      intro τ hτ
      obtain ⟨m₁, hm₁X, hm₁L⟩ := a3b4b_punctured_lift DV κ.left (a3b4b_puncturedPoint ℂ τ hτ)
        (by rw [a3b4b_puncturedPoint_toBase]; exact Over.w κ)
      have hm₁ : m₁ ≫ DV.toX ≫ (a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p =
          𝟙 _ := by
        rw [reassoc_of% hm₁X]
        exact Over.w κ
      have heq : (a3b4b_centreLift DI x τ).left ≫ g = m₁ ≫ f := by
        refine a3b4b_punctured_ext D _ _ (a3b4b_puncturedPoint ℂ τ hτ) ?_ ?_ ?_
        · rw [Category.assoc, hgL, a3b4b_centreLift_toLine, a3b4b_puncturedPoint_comp]
        · rw [Category.assoc, hL, hm₁L]
        · rw [Category.assoc, Category.assoc, hgX, reassoc_of% a3b4b_centreLift_toX, hX,
            reassoc_of% hm₁X, hκ']
          change x.left ≫ (pullback.diagonal p).toImage ≫ (pullback.diagonal p).imageι = _
          rw [Scheme.Hom.toImage_imageι]
      refine ⟨Point.underlying (Over.homMk m₁ hm₁ : ComplexPoint (Over.mk
        (DV.toX ≫ (a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p))), ?_⟩
      have : φ τ = Point.map (Over.homMk f (by simp only [Over.mk_hom]; rw [reassoc_of% hX]) :
          Over.mk
          (DV.toX ≫ (a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p) ⟶
            Over.mk (D.toX ≫ pullback.fst p p ≫ p)) (Over.homMk m₁ hm₁) := by
        simp only [φ]
        rw [← a3b4b_centreLift_eq]
        apply Over.OverMorphism.ext
        exact heq
      rw [this]
      rfl
    have hall : ∀ τ, φ τ ∈ S := by
      have hcl : closure ({0}ᶜ : Set ℂ) ⊆ φ ⁻¹' S :=
        closure_minimal (fun τ hτ => hφS τ hτ) (hSc.preimage hφ)
      rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at hcl
      exact fun τ => hcl (Set.mem_univ τ)
    have := hall (a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm z))
    simp only [φ, ← hz] at this
    exact this

end HodgeLean.Adapters
