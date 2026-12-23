module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4Proofs
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4a

@[expose] public section

/-! # Diagonal normal-cone specialization
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

universe u

theorem a3b4_normalBundle_finiteType
    (X : Scheme.{u}) [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (H : (a3b3_normalDiagramMap X I).Coequifibered) :
    LocallyOfFiniteType (a3b3_normalBundleProj X I H) ∧
      IsAffineHom (a3b3_normalBundleProj X I H) :=
  a3b4_normalBundle_finiteType_aux X I H

example
    (X : Scheme.{u}) [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (H : (a3b3_normalDiagramMap X I).Coequifibered) :
    LocallyOfFiniteType (a3b3_normalBundleProj X I H) ∧
      IsAffineHom (a3b3_normalBundleProj X I H) :=
  a3b4_normalBundle_finiteType X I H

theorem a3b4_total_smooth
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p)) :
    Smooth D.toLine ∧ Smooth (D.toX ≫ pullback.fst p p ≫ p) ∧
      Smooth (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) ≫
          pullback.fst p p ≫ p) :=
  a3b4_total_smooth_aux D

example
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p)) :
    Smooth D.toLine ∧ Smooth (D.toX ≫ pullback.fst p p ≫ p) ∧
      Smooth (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) ≫
          pullback.fst p p ≫ p) :=
  a3b4_total_smooth D

theorem a3b4_zeroSection
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p) :
    ∃ s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)),
      ∀ y, a3b4_anMap (q' := p)
        (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
        (a3b4_tangentProj_comp p eT heT) (s y) = y :=
  a3b4_zeroSection_aux eT heT

example
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p) :
    ∃ s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)),
      ∀ y, a3b4_anMap (q' := p)
        (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
        (a3b4_tangentProj_comp p eT heT) (s y) = y :=
  a3b4_zeroSection eT heT

theorem a3b4_centreFamily_support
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine) :
    ∀ z : a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p),
      a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
          (by rw [reassoc_of% hgX]) z ∈
        a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)) ↔
      Point.underlying (a3b4_anMap (q' := p)
          (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
          (by simp only [Category.assoc]) z) ∈ closure {u} ∩ closure {v} :=
  a3b4_centreFamily_support_aux D u v DV f hf hX hL DI g hg hgX hgL

example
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine) :
    ∀ z : a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p),
      a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
          (by rw [reassoc_of% hgX]) z ∈
        a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)) ↔
      Point.underlying (a3b4_anMap (q' := p)
          (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
          (by simp only [Category.assoc]) z) ∈ closure {u} ∩ closure {v} :=
  a3b4_centreFamily_support D u v DV f hf hX hL DI g hg hgX hgL

theorem a3b4_centreFamily_homotopy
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (n : ℕ)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)))ᶜ) n)
    (A : Set (a3b4_an p))
    (hA : ∀ y : a3b4_an p, Point.underlying y ∈ closure {u} ∩ closure {v} → y ∈ A)
    (σ₀ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ₀ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ₀ y) = y)
    (htσ₀ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ₀ y)) = 0)
    (σ₁ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ₁ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ₁ y) = y)
    (htσ₁ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ₁ y)) = 1) :
    ∃ h₀ h₁,
      relativeCohomologyMap ℚ n
        (a3b4_supportPairMap
          (TopCat.ofHom σ₀ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
            (by rw [reassoc_of% hgX])) A
          (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₀) β' =
      relativeCohomologyMap ℚ n
        (a3b4_supportPairMap
          (TopCat.ofHom σ₁ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
            (by rw [reassoc_of% hgX])) A
          (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₁) β' :=
  a3b4_centreFamily_homotopy_aux D u v DV f hf hX hL DI g hg hgX hgL n β' A hA σ₀ hσ₀ htσ₀ σ₁ hσ₁
    htσ₁

example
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (n : ℕ)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)))ᶜ) n)
    (A : Set (a3b4_an p))
    (hA : ∀ y : a3b4_an p, Point.underlying y ∈ closure {u} ∩ closure {v} → y ∈ A)
    (σ₀ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ₀ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ₀ y) = y)
    (htσ₀ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ₀ y)) = 0)
    (σ₁ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ₁ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ₁ y) = y)
    (htσ₁ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ₁ y)) = 1) :
    ∃ h₀ h₁,
      relativeCohomologyMap ℚ n
        (a3b4_supportPairMap
          (TopCat.ofHom σ₀ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
            (by rw [reassoc_of% hgX])) A
          (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₀) β' =
      relativeCohomologyMap ℚ n
        (a3b4_supportPairMap
          (TopCat.ofHom σ₁ ≫ a3b4_anMap (q' := D.toX ≫ pullback.fst p p ≫ p) g
            (by rw [reassoc_of% hgX])) A
          (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₁) β' :=
  a3b4_centreFamily_homotopy D u v DV f hf hX hL DI g hg hgX hgL n β' A hA σ₀ hσ₀ htσ₀ σ₁ hσ₁ htσ₁

theorem a3b4_unitRestriction
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    [Smooth (D.toX ≫ pullback.fst p p ≫ p)]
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)))ᶜ) (2 * (cV + cW)))
    (hβ' : a3b4_IsCycleClass (D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle f (a3b2_isNoetherian D)) (cV + cW) β')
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
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₁) β' =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p)
          (by simp)) A
          (a3b4_cycleSupport (pullback.fst p p ≫ p)
            (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance)) h₂) β :=
  a3b4_unitRestriction_aux D u v cV cW hcV hcW DV f hf hX hL DI g hg hgX hgL β' hβ' β hβ A hA σ hσ
    htσ

example
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    [Smooth (D.toX ≫ pullback.fst p p ≫ p)]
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)))ᶜ) (2 * (cV + cW)))
    (hβ' : a3b4_IsCycleClass (D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle f (a3b2_isNoetherian D)) (cV + cW) β')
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
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₁) β' =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p)
          (by simp)) A
          (a3b4_cycleSupport (pullback.fst p p ≫ p)
            (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance)) h₂) β :=
  a3b4_unitRestriction D u v cV cW hcV hcW DV f hf hX hL DI g hg hgX hgL β' hβ' β hβ A hA σ hσ htσ

theorem a3b4_zeroRestriction
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    [Smooth (D.toX ≫ pullback.fst p p ≫ p)]
    (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation ℂ (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)))ᶜ) (2 * (cV + cW)))
    (hβ' : a3b4_IsCycleClass (D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle f (a3b2_isNoetherian D)) (cV + cW) β')
    (β₀ : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) ≫
        pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)))ᶜ)
      (2 * (cV + cW)))
    (hβ₀ : haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (cV + cW) β₀)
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
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₁) β' =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (TopCat.ofHom s) A
          (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _))) h₂) β₀ :=
  a3b4_zeroRestriction_aux D u v hpr cV cW hcV hcW DV f hf hX hL e he DI g hg hgX hgL eT heT s hs β'
    hβ' β₀ hβ₀ A hA σ hσ htσ

example
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    [Smooth (D.toX ≫ pullback.fst p p ≫ p)]
    (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation ℂ (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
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
    (g : DI.M ⟶ D.M) (hg : IsClosedImmersion g)
    (hgX : g ≫ D.toX = DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι)
    (hgL : g ≫ D.toLine = DI.toLine)
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (β' : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an (D.toX ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport (D.toX ≫ pullback.fst p p ≫ p)
          (a3b3_imageCycle f (a3b2_isNoetherian D)))ᶜ) (2 * (cV + cW)))
    (hβ' : a3b4_IsCycleClass (D.toX ≫ pullback.fst p p ≫ p)
      (a3b3_imageCycle f (a3b2_isNoetherian D)) (cV + cW) β')
    (β₀ : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) ≫
        pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)))ᶜ)
      (2 * (cV + cW)))
    (hβ₀ : haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (cV + cW) β₀)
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
          (a3b3_imageCycle f (a3b2_isNoetherian D))) h₁) β' =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (TopCat.ofHom s) A
          (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _))) h₂) β₀ :=
  a3b4_zeroRestriction D u v hpr cV cW hcV hcW DV f hf hX hL e he DI g hg hgX hgL eT heT s hs β' hβ'
    β₀ hβ₀ A hA σ hσ htσ

theorem a3b4_thom
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (C : AlgebraicCycle (a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
      (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ℚ)
    (γ : AlgebraicCycle Y ℚ)
    (hC : ∀ η, C η ≠ 0 → ∃ y : Y, closure {η} =
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))) ⁻¹' closure {pullback.diagonal p y})
    (hγ : ∀ y, γ y = a3b3_fullPreimageCoeff (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p))) C (pullback.diagonal p y))
    (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (a3b3_normalBundleProj
      (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered
        (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ C)ᶜ) (2 * c))
    (hβ : haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ C c β) :
    ∃ h, a3b4_IsCycleClass p γ c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap (TopCat.ofHom s) _ _ h) β) :=
  a3b4_thom_aux eT heT s hs C γ hC hγ c β hβ

example
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (C : AlgebraicCycle (a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
      (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))) ℚ)
    (γ : AlgebraicCycle Y ℚ)
    (hC : ∀ η, C η ≠ 0 → ∃ y : Y, closure {η} =
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))) ⁻¹' closure {pullback.diagonal p y})
    (hγ : ∀ y, γ y = a3b3_fullPreimageCoeff (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p))) C (pullback.diagonal p y))
    (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (a3b3_normalBundleProj
      (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered
        (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ C)ᶜ) (2 * c))
    (hβ : haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ C c β) :
    ∃ h, a3b4_IsCycleClass p γ c
      (relativeCohomologyMap ℚ (2 * c) (a3b4_supportPairMap (TopCat.ofHom s) _ _ h) β) :=
  a3b4_thom eT heT s hs C γ hC hγ c β hβ

theorem a3b4_diagonal_cup
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of ℂ)) (S T : TopologicalSpace.Closeds (a3b4_an p))
    (m n : ℕ) (β : RelativeCohomology ℚ (TopPair.ofSubset (S : Set (a3b4_an p))ᶜ) m)
    (γ : RelativeCohomology ℚ (TopPair.ofSubset (T : Set (a3b4_an p))ᶜ) n) :
    ∃ h, relativeCohomologyMap ℚ (m + n)
        (a3b4_supportPairMap
          (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p) (by simp))
          ((S ⊓ T : TopologicalSpace.Closeds (a3b4_an p)) : Set (a3b4_an p))
          (((S.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom.continuous) ⊓
            (T.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
              pullback.condition.symm).hom.continuous) :
              TopologicalSpace.Closeds (a3b4_an (pullback.fst p p ≫ p))) :
            Set (a3b4_an (pullback.fst p p ≫ p))) h)
        (ccm15_relativeCup (a3b4_an (pullback.fst p p ≫ p))
          (S.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom.continuous)
          (T.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
            pullback.condition.symm).hom.continuous) m n
          (relativeCohomologyMap ℚ m (ccm17_preimagePair _ _
            (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom S) β)
          (relativeCohomologyMap ℚ n (ccm17_preimagePair _ _
            (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
              pullback.condition.symm).hom T) γ)) =
      ccm15_relativeCup (a3b4_an p) S T m n β γ :=
  a3b4_diagonal_cup_aux p S T m n β γ

example
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of ℂ)) (S T : TopologicalSpace.Closeds (a3b4_an p))
    (m n : ℕ) (β : RelativeCohomology ℚ (TopPair.ofSubset (S : Set (a3b4_an p))ᶜ) m)
    (γ : RelativeCohomology ℚ (TopPair.ofSubset (T : Set (a3b4_an p))ᶜ) n) :
    ∃ h, relativeCohomologyMap ℚ (m + n)
        (a3b4_supportPairMap
          (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p) (by simp))
          ((S ⊓ T : TopologicalSpace.Closeds (a3b4_an p)) : Set (a3b4_an p))
          (((S.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom.continuous) ⊓
            (T.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
              pullback.condition.symm).hom.continuous) :
              TopologicalSpace.Closeds (a3b4_an (pullback.fst p p ≫ p))) :
            Set (a3b4_an (pullback.fst p p ≫ p))) h)
        (ccm15_relativeCup (a3b4_an (pullback.fst p p ≫ p))
          (S.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom.continuous)
          (T.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
            pullback.condition.symm).hom.continuous) m n
          (relativeCohomologyMap ℚ m (ccm17_preimagePair _ _
            (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom S) β)
          (relativeCohomologyMap ℚ n (ccm17_preimagePair _ _
            (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
              pullback.condition.symm).hom T) γ)) =
      ccm15_relativeCup (a3b4_an p) S T m n β γ :=
  a3b4_diagonal_cup p S T m n β γ

theorem a3b4_specialization_eq
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation ℂ (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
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
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (γ : AlgebraicCycle Y ℚ)
    (hγ : ∀ y : Y, γ y = a3b3_fullPreimageCoeff
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
      (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (pullback.diagonal p y))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (pullback.fst p p ≫ p))
      (a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance))ᶜ) (2 * (cV + cW)))
    (hβ : a3b4_IsCycleClass (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) (cV + cW) β)
    (β₀ : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) ≫
        pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)))ᶜ)
      (2 * (cV + cW)))
    (hβ₀ : haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (cV + cW) β₀) :
    ∃ h₁ h₂,
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p)
          (by simp)) (a3b4_cycleSupport p γ)
          (a3b4_cycleSupport (pullback.fst p p ≫ p)
            (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance)) h₁) β =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (TopCat.ofHom s) (a3b4_cycleSupport p γ)
          (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _))) h₂) β₀ :=
  a3b4_specialization_eq_aux D u v hpr cV cW hcV hcW DV f hf hX hL e he eT heT s hs γ hγ β hβ β₀ hβ₀

example
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (DV : A3b2Deformation ℂ (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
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
    (eT : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered p) ≅
      a3b3_normalBundle (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
    (heT : eT.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) =
      a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p) ≫ pullback.diagonal p)
    (s : C(a3b4_an p, a3b4_an (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)))
    (hs : ∀ y, a3b4_anMap (q' := p)
      (eT.inv ≫ a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered p))
      (a3b4_tangentProj_comp p eT heT) (s y) = y)
    (γ : AlgebraicCycle Y ℚ)
    (hγ : ∀ y : Y, γ y = a3b3_fullPreimageCoeff
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)))
      (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (pullback.diagonal p y))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (pullback.fst p p ≫ p))
      (a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance))ᶜ) (2 * (cV + cW)))
    (hβ : a3b4_IsCycleClass (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) (cV + cW) β)
    (β₀ : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an
      (a3b3_normalBundleProj (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)) ≫
        pullback.fst p p ≫ p))
      (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)))ᶜ)
      (2 * (cV + cW)))
    (hβ₀ : haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).1
      haveI := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
          (a3b3_diagonalIdeal p))).2
      a3b4_IsCycleClass _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _)) (cV + cW) β₀) :
    ∃ h₁ h₂,
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p)
          (by simp)) (a3b4_cycleSupport p γ)
          (a3b4_cycleSupport (pullback.fst p p ≫ p)
            (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance)) h₁) β =
      relativeCohomologyMap ℚ (2 * (cV + cW))
        (a3b4_supportPairMap (TopCat.ofHom s) (a3b4_cycleSupport p γ)
          (a3b4_cycleSupport _ (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
          _))) h₂) β₀ :=
  a3b4_specialization_eq D u v hpr cV cW hcV hcW DV f hf hX hL e he eT heT s hs γ hγ β hβ β₀ hβ₀

set_option maxHeartbeats 400000 in

theorem a3b4_diagonal_specialization
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p] (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (pullback.fst p p ≫ p))
      (a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance))ᶜ) (2 * (cV + cW)))
    (hβ : a3b4_IsCycleClass (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) (cV + cW) β) :
    ∃ γ : AlgebraicCycle Y ℚ,
      (∀ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
        closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
          irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme →
        γ ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) =
          a3i_serreMult Y ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) u v) ∧
      ∃ h, a3b4_IsCycleClass p γ (cV + cW)
        (relativeCohomologyMap ℚ (2 * (cV + cW))
          (a3b4_supportPairMap
            (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p) (by simp))
            (a3b4_cycleSupport p γ) _ h) β) := by
  obtain ⟨D⟩ := a3b2_exists ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
    (a3b3_diagonalIdeal p)
  obtain ⟨DV⟩ := a3b2_exists ℂ (a3b3_productIdeal p u v).subscheme
    ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
    ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι)
  obtain ⟨f, hf, hX, hL⟩ := a3b2_subvariety D (a3b3_productIdeal p u v) DV
  obtain ⟨e, -, -, he⟩ := a3b3_coneEmbedding D
  obtain ⟨eT, heT, -⟩ := a3b3_tangentBundle_normalBundle p
  obtain ⟨s, hs⟩ := a3b4_zeroSection eT heT
  have := (a3b4_total_smooth D).2.2
  have := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
    (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))).2
  obtain ⟨β₀, hβ₀⟩ := a3b4a_cycleClass_exists (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)
    (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
      (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) _))
    (cV + cW)
    (fun η hη => a3b4b_cone_coheight D u v hpr cV cW hcV hcW DV f hf hX hL e he η hη)
  obtain ⟨q, γ, d, -, hγ, -⟩ := a3b3_coneCycle_zeroSectionGysin D u v hpr DV f hf hX hL e he
  obtain ⟨h₀, hcl⟩ := a3b4_thom eT heT s hs _ γ (fun η hη => by
    obtain ⟨w, -, hw⟩ := a3b3_coneCycle_support D u v hpr DV f hf hX hL e he η hη
    exact ⟨_, hw⟩) hγ (cV + cW) β₀ hβ₀
  obtain ⟨h₁, h₂, heq⟩ := a3b4_specialization_eq D u v hpr cV cW hcV hcW DV f hf hX hL e he
    eT heT s hs γ hγ β hβ β₀ hβ₀
  refine ⟨γ, fun w hw => ?_, h₁, ?_⟩
  · rw [hγ, (a3b3_fullPreimageCoeff_eq_diagonalEuler D u v hpr DV f hf hX hL e he w hw _ rfl).2
      _ le_rfl]
    unfold a3s_chi a3i_serreMult
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [a3b3_diagonalTor_length p u v _ i]
  · rw [heq]
    exact hcl

end HodgeLean.Adapters
