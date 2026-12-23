module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCone
public import HodgeLean.Adapters.NormalConeB3

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b4b_centre_mem_support
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [IsIntegral Y]
    [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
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
    (γ : AlgebraicCycle Y ℚ)
    (hγ : ∀ y : Y, γ y = a3b3_fullPreimageCoeff
      (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
      (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          _)) (pullback.diagonal p y))
    (x : Y) (hx : x ∈ closure {u} ∩ closure {v}) :
    ∃ ξ ∈ γ.support, x ∈ closure {ξ} := by
  let K := a3b3_productIdeal p u v
  have hfst : pullback.fst p p (pullback.diagonal p x) = x := by
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
    rfl
  have hsnd : pullback.snd p p (pullback.diagonal p x) = x := by
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
    rfl
  have hδK : pullback.diagonal p x ∈ K.support := by
    simp only [K, a3b3_productIdeal, Scheme.IdealSheafData.support_sup,
      Scheme.IdealSheafData.support_comap]
    refine ⟨?_, ?_⟩
    · change pullback.fst p p (pullback.diagonal p x) ∈ (ccm3_primeIdeal Y u).support
      rw [hfst]
      exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.2 le_rfl hx.1
    · change pullback.snd p p (pullback.diagonal p x) ∈ (ccm3_primeIdeal Y v).support
      rw [hsnd]
      exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.2 le_rfl hx.2
  have hδΔ : pullback.diagonal p x ∈ (a3b3_diagonalIdeal p).support :=
    Scheme.Hom.range_subset_ker_support _ ⟨x, rfl⟩
  obtain ⟨κ, hκ⟩ : pullback.diagonal p x ∈ Set.range K.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hδK
  have hκJ : κ ∈ ((a3b3_diagonalIdeal p).comap K.subschemeι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change K.subschemeι κ ∈ (a3b3_diagonalIdeal p).support
    rw [hκ]
    exact hδΔ
  obtain ⟨c, hc⟩ := a3b4b_zeroFibre_surjective DV κ hκJ
  let π := a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
    (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p))
  let n := e (a3b2_zeroFibreMap DV f hL c)
  have hπn : π n = pullback.diagonal p x := by
    have h1 := a3b4b_coneEmbedding_proj D _ e he
    have h2 : a3b2_zeroFibreMap DV f hL ≫ pullback.fst D.toLine (a3b2_point k 0) =
        pullback.fst DV.toLine (a3b2_point k 0) ≫ f := pullback.lift_fst _ _ _
    have h3 : a3b2_zeroFibreMap DV f hL ≫ e ≫ π =
        pullback.fst DV.toLine (a3b2_point k 0) ≫ DV.toX ≫ K.subschemeι := by
      rw [h1, reassoc_of% h2, hX]
    have h4 := congrArg (fun φ => φ c) h3
    simp only [Scheme.Hom.comp_apply] at h4
    rw [hc, hκ] at h4
    exact h4
  have hn : n ∈ (a3b2_zeroFibreMap DV f hL ≫ e).ker.support :=
    Scheme.Hom.range_subset_ker_support _ ⟨c, rfl⟩
  obtain ⟨n', hn'⟩ : n ∈ Set.range (a3b2_zeroFibreMap DV f hL ≫ e).ker.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hn
  let η' := genericPoints.ofComponent
    (⟨irreducibleComponent n', irreducibleComponent_mem_irreducibleComponents n'⟩ :
      irreducibleComponents _)
  have hη'n : n' ∈ closure {η'.1} := by
    rw [(genericPoints.isGenericPoint_ofComponent _).def]
    exact mem_irreducibleComponent
  let η := (a3b2_zeroFibreMap DV f hL ≫ e).ker.subschemeι η'.1
  have hCη : a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
      (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) _) η ≠
        0 := by
    simp only [η, a3b3_imageCycle]
    rw [a3b2_idealCycle_apply _ _ _ η']
    exact_mod_cast (a3b2_genericLength_pos _ _ η').ne'
  have hnη : n ∈ closure {η} := by
    rw [← hn']
    have := image_closure_subset_closure_image
      (f := (a3b2_zeroFibreMap DV f hL ≫ e).ker.subschemeι) (s := {η'.1})
      (Scheme.Hom.continuous _) ⟨n', hη'n, rfl⟩
    rwa [Set.image_singleton] at this
  obtain ⟨w, -, hw⟩ := a3b3_coneCycle_support D u v hpr DV f hf hX hL e he η hCη
  let w' := (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w
  have hπw : π n ∈ closure {pullback.diagonal p w'} := by
    have : n ∈ π ⁻¹' closure {pullback.diagonal p w'} := hw ▸ hnη
    exact this
  rw [hπn] at hπw
  have hxw : x ∈ closure {w'} := by
    rw [(pullback.diagonal p).isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    exact hπw
  refine ⟨w', ?_, hxw⟩
  rw [Function.mem_support, hγ, a3b3_fullPreimageCoeff_eq π _ _ η hw]
  exact hCη

end HodgeLean.Adapters
