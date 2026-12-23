module

public import HodgeLean.Adapters.NormalConeB4Defs
public import HodgeLean.Adapters.NormalConeB2
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bSection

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

section Ring
variable {R : Type*} [CommRing R]

def a3b4b_coneAug (J : Ideal R) : a3cc3_normalConeRing J →+* R ⧸ J :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk J).comp
      (Polynomial.constantCoeff.comp (reesAlgebra J).val.toRingHom)) (fun a ha => by
    have hle : J.map (algebraMap R (reesAlgebra J)) ≤ RingHom.ker ((Ideal.Quotient.mk J).comp
        (Polynomial.constantCoeff.comp (reesAlgebra J).val.toRingHom)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      simpa using hb
    exact hle ha)

theorem a3b4b_coneAug_algebraMap (J : Ideal R) (r : R) :
    a3b4b_coneAug J (algebraMap R _ r) = Ideal.Quotient.mk J r := by
  rw [IsScalarTower.algebraMap_apply R (reesAlgebra J) (a3cc3_normalConeRing J)]
  change Ideal.Quotient.mk J (Polynomial.constantCoeff (algebraMap R (Polynomial R) r)) = _
  simp

theorem a3b4b_coneQuotient_algebraMap (J : Ideal R) (r : R) :
    a3b2_coneQuotient J (algebraMap R (a3cc3_deformationAlgebra J) r) =
      algebraMap R (a3cc3_normalConeRing J) r := by
  change (a3b1_specialFiberAlgEquiv R J) (Ideal.Quotient.mk _ (algebraMap R _ r)) = _
  rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

def a3b4b_conePrime (J : Ideal R) (𝔭 : PrimeSpectrum R) (h : J ≤ 𝔭.asIdeal) :
    PrimeSpectrum (a3cc3_normalConeRing J) :=
  haveI : (𝔭.asIdeal.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact h)
  ⟨(𝔭.asIdeal.map (Ideal.Quotient.mk J)).comap (a3b4b_coneAug J), Ideal.IsPrime.comap _⟩

theorem a3b4b_conePrime_comap (J : Ideal R) (𝔭 : PrimeSpectrum R) (h : J ≤ 𝔭.asIdeal) :
    ((a3b4b_conePrime J 𝔭 h).asIdeal.comap (a3b2_coneQuotient J)).comap
      (algebraMap R (a3cc3_deformationAlgebra J)) = 𝔭.asIdeal := by
  rw [Ideal.comap_comap]
  have : (a3b2_coneQuotient J).comp (algebraMap R (a3cc3_deformationAlgebra J)) =
      algebraMap R (a3cc3_normalConeRing J) :=
    RingHom.ext (a3b4b_coneQuotient_algebraMap J)
  rw [this]
  change Ideal.comap _ (Ideal.comap _ _) = _
  rw [Ideal.comap_comap]
  have : (a3b4b_coneAug J).comp (algebraMap R (a3cc3_normalConeRing J)) = Ideal.Quotient.mk J :=
    RingHom.ext (a3b4b_coneAug_algebraMap J)
  rw [this, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 h]

theorem a3b4b_conormalToCone_algebraMap (J : Ideal R) (r : R) :
    a3b3_conormalToCone J (algebraMap R (a3b3_conormalAlg J) r) =
      algebraMap R (a3cc3_normalConeRing J) r := by
  rw [IsScalarTower.algebraMap_apply R (SymmetricAlgebra R J.Cotangent) (a3b3_conormalAlg J),
    Ideal.Quotient.algebraMap_eq, a3b3_conormalToCone]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (AlgHom.commutes _ r)

end Ring

theorem a3b4b_zeroFibre_surjective {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (x : X) (hx : x ∈ I.support) :
    ∃ c : a3b2_zeroFibre D, D.toX (pullback.fst D.toLine (a3b2_point k 0) c) = x := by
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.1 := by
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
    exact ⟨U, hU⟩
  set 𝔭 := U.2.primeIdealOf ⟨x, hxU⟩
  have hJ : I.ideal U ≤ 𝔭.asIdeal := by
    intro f hf
    by_contra hfp
    have h1 : 𝔭 ∈ (PrimeSpectrum.basicOpen f : Set _) := hfp
    rw [← U.2.fromSpec_preimage_basicOpen] at h1
    have h2 : U.2.fromSpec 𝔭 ∈ X.basicOpen f := h1
    rw [U.2.fromSpec_primeIdealOf] at h2
    have h3 := (Scheme.IdealSheafData.mem_support_iff_of_mem hxU).1 hx
    rw [Scheme.mem_zeroLocus_iff] at h3
    exact h3 f hf h2
  obtain ⟨e, he⟩ := a3b2_zeroFibre_cone D U
  let P : Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))) :=
    a3b4b_conePrime (I.ideal U) 𝔭 hJ
  set a := e.inv P
  refine ⟨((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι a, ?_⟩
  have h1 : (D.chart U).hom (a3b2_zeroFibreRestrict D U a) =
      Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U)))
        (a3b4b_conePrime (I.ideal U) 𝔭 hJ) := by
    have hea : e.hom a = P := by
      simp only [a]
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply, hea]
  have h2 := congrArg (fun φ => φ (a3b2_zeroFibreRestrict D U a)) (D.chart_toX U)
  simp only [Scheme.Hom.comp_apply, h1] at h2
  have h3 : U.2.isoSpec.hom ((D.toX ∣_ U.1) (a3b2_zeroFibreRestrict D U a)) =
      U.2.isoSpec.hom ⟨x, hxU⟩ := by
    rw [← h2]
    apply PrimeSpectrum.ext
    exact a3b4b_conePrime_comap (I.ideal U) 𝔭 hJ
  have h4 := U.2.isoSpec.hom.isOpenEmbedding.injective h3
  have h6 : D.toX (pullback.fst D.toLine (a3b2_point k 0)
      (((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι a)) =
      U.1.ι ((D.toX ∣_ U.1) (a3b2_zeroFibreRestrict D U a)) := by
    rw [← Scheme.Hom.comp_apply (D.toX ∣_ U.1) U.1.ι, morphismRestrict_ι, Scheme.Hom.comp_apply,
      a3b2_zeroFibreRestrict, ← Scheme.Hom.comp_apply (_ ∣_ _) (D.toX ⁻¹ᵁ U.1).ι,
      morphismRestrict_ι, Scheme.Hom.comp_apply]
  rw [h6, h4]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem a3b4b_normalChart_proj {X : Scheme.{u}} (I : X.IdealSheafData)
    (H : (a3b3_normalDiagramMap X I).Coequifibered) (U : X.affineOpens) :
    a3b3_normalChart X I H U ≫ a3b3_normalBundleProj X I H =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U)))) ≫
        U.2.fromSpec := by
  have : ((Scheme.AffineZariskiSite.relativeGluingData H).functor ⋙
      Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  change colimit.ι _ _ ≫ (Scheme.AffineZariskiSite.relativeGluingData H).toBase = _
  rw [Scheme.Cover.RelativeGluingData.ι_toBase]
  simp only [Scheme.AffineZariskiSite.relativeGluingData, NatTrans.comp_app,
    Functor.whiskerRight_app, Category.assoc, Scheme.AffineZariskiSite.restrictIsoSpec_inv_app]
  rfl

theorem a3b4b_coneEmbedding_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (H : (a3b3_normalDiagramMap X I).Coequifibered)
    (e : a3b2_zeroFibre D ⟶ a3b3_normalBundle X I H)
    (he : ∀ U : X.affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) ≫
            a3b3_normalChart X I H U) :
    e ≫ a3b3_normalBundleProj X I H = pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX := by
  apply Scheme.hom_ext_of_forall
  intro z
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, D.toX (pullback.fst D.toLine (a3b2_point k 0) z) ∈ U.1 :=
      by
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top X).ge
        (Set.mem_univ (D.toX (pullback.fst D.toLine (a3b2_point k 0) z))))
    exact ⟨U, hU⟩
  refine ⟨(pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1), hxU, ?_⟩
  obtain ⟨g, hg1, hg2⟩ := he U
  have r1 : Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U)))) =
      Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1)
          (a3cc3_deformationAlgebra (I.ideal U)))) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    simp only [RingHom.comp_apply, a3b4b_conormalToCone_algebraMap,
      a3b4b_coneQuotient_algebraMap]
  rw [reassoc_of% hg2, a3b4b_normalChart_proj, reassoc_of% r1, reassoc_of% hg1,
    reassoc_of% (D.chart_toX U)]
  change _ ≫ (D.toX ∣_ U.1) ≫ U.2.isoSpec.hom ≫ U.2.isoSpec.inv ≫ U.1.ι = _
  rw [Iso.hom_inv_id_assoc, morphismRestrict_ι, a3b2_zeroFibreRestrict, morphismRestrict_ι_assoc]

end HodgeLean.Adapters
