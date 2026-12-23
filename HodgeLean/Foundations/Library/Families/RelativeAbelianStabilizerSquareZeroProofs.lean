module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison
import HodgeLean.Foundations.Library.Families.SquareZeroLineObstructionTensorPower
import HodgeLean.Ported.Hironaka.Scheme.BlowUp.Transform.StrictTransform
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_isPullback_snd_specMap_algebraOfHom
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_algebraMap_sections_pullback

/-! # Infinitesimal cancellation for a translation stabilizer

An invertible tensor exponent and stability across a square-zero quotient imply
stability of the original line.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra CerednikDrinfeld.QM

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZero

open WeilModuliSmallLiftRosatiRigid WeilModuliSmallLiftLineObstruction
open SquareZeroLineObstructionTensorPower

private theorem specMap_surjective_of_ker_sq_eq_bot {C C₀ : Type u}
    [CommRing C] [CommRing C₀] (ψ : C →+* C₀) (hψ : Function.Surjective ψ)
    (hsq : RingHom.ker ψ ^ 2 = ⊥) :
    Function.Surjective (Spec.map (CommRingCat.ofHom ψ)) := by
  change Function.Surjective (PrimeSpectrum.comap ψ)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ ψ hψ,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro a ha
  refine ⟨2, ?_⟩
  change a ^ 2 ∈ (⊥ : Ideal C)
  simpa only [hsq] using Ideal.pow_mem_pow ha 2

private theorem specMap_ker_sq_eq_bot {C C₀ : Type u}
    [CommRing C] [CommRing C₀] (ψ : C →+* C₀) (hψ : Function.Surjective ψ)
    (hsq : RingHom.ker ψ ^ 2 = ⊥) :
    (Spec.map (CommRingCat.ofHom ψ)).ker ^ 2 = ⊥ := by
  let σ := Spec.map (CommRingCat.ofHom ψ)
  haveI : IsClosedImmersion σ :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ψ) hψ
  let e := Scheme.ΓSpecIso (CommRingCat.of C)
  let e₀ := Scheme.ΓSpecIso (CommRingCat.of C₀)
  have he : Function.Bijective e.inv.hom := ConcreteCategory.bijective_of_isIso e.inv
  have he₀ : Function.Bijective e₀.inv.hom := ConcreteCategory.bijective_of_isIso e₀.inv
  have hcomp : (RingHom.ker σ.appTop.hom).comap e.inv.hom = RingHom.ker ψ := by
    rw [RingHom.comap_ker]
    change RingHom.ker (e.inv ≫ σ.appTop).hom = RingHom.ker ψ
    rw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)]
    exact RingHom.ker_comp_of_injective ψ he₀.1
  apply Scheme.IdealSheafData.ext_of_isAffine
  let V : (Spec (CommRingCat.of C)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  change (σ.ker.ideal V) ^ 2 = ⊥
  rw [σ.ker_apply]
  change RingHom.ker σ.appTop.hom ^ 2 = ⊥
  rw [← Ideal.map_comap_of_surjective e.inv.hom he.2 (RingHom.ker σ.appTop.hom),
    hcomp, ← Ideal.map_pow, hsq, Ideal.map_bot]

private theorem mulRight_compare {B : Type u} [CommRing B] {A S S₀ : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (t : S ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f) (σ : S₀ ⟶ S) :
    let t₀ := σ ≫ t
    let r := pullback.map f t₀ f t (𝟙 A) σ (𝟙 _) (by simp) (by simp [t₀])
    r ≫ L.mulRight t x = L.mulRight t₀ (schemeHomOverComp σ rfl x) := by
  dsimp only
  let t₀ := σ ≫ t
  let r := pullback.map f t₀ f t (𝟙 A) σ (𝟙 _) (by simp) (by simp [t₀])
  have hr₁ : r ≫ pullback.fst f t = pullback.fst f t₀ := by simp [r]
  have hr₂ : r ≫ pullback.snd f t = pullback.snd f t₀ ≫ σ := by simp [r]
  have hr : r ≫ pullback.snd f t ≫ t = pullback.snd f t₀ ≫ t₀ := by
    rw [← Category.assoc, hr₂, Category.assoc]
  have hleft : schemeHomOverComp r hr (L.fstPoint t) = L.fstPoint t₀ :=
    Subtype.ext hr₁
  have hright : schemeHomOverComp r hr (L.sndPoint t x) =
      L.sndPoint t₀ (schemeHomOverComp σ rfl x) := by
    apply Subtype.ext
    change r ≫ pullback.snd f t ≫ x.1 = pullback.snd f t₀ ≫ σ ≫ x.1
    rw [← Category.assoc, hr₂, Category.assoc]
  have h := L.mul_natural _ _ r hr (L.fstPoint t) (L.sndPoint t x)
  rw [hleft, hright] at h
  exact congrArg Subtype.val h

private noncomputable def pullbackRestrictedIso {A X Y X' Y' : Scheme.{u}}
    (j : X' ⟶ X) (j₀ : Y' ⟶ Y) (rW : Y' ⟶ X') (r : Y ⟶ X)
    (hW : rW ≫ j = j₀ ≫ r) (g : X ⟶ A) (g₀ : Y ⟶ A) (hg : r ≫ g = g₀)
    (M : A.Modules) :
    (Scheme.Modules.pullback rW).obj
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj M)) ≅
      (Scheme.Modules.pullback j₀).obj ((Scheme.Modules.pullback g₀).obj M) :=
  (Scheme.Modules.pullbackComp rW j).app _ ≪≫
    (Scheme.Modules.pullbackCongr hW).app _ ≪≫
    ((Scheme.Modules.pullbackComp j₀ r).app _).symm ≪≫
    (Scheme.Modules.pullback j₀).mapIso
      ((Scheme.Modules.pullbackComp r g).app M ≪≫ (Scheme.Modules.pullbackCongr hg).app M)

private theorem exists_common_affine_chart {S S₀ : Scheme.{u}} (σ : S₀ ⟶ S)
    [IsClosedImmersion σ] (z : S₀) {U : S.Opens} {V : S₀.Opens}
    (hzU : σ z ∈ U) (hzV : z ∈ V) :
    ∃ W : S.Opens, IsAffineOpen W ∧ σ z ∈ W ∧ W ≤ U ∧ σ ⁻¹ᵁ W ≤ V := by
  obtain ⟨E, hE, hpre⟩ := σ.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let E' : S.Opens := ⟨E, hE⟩
  have hzE : σ z ∈ E' := by
    change z ∈ σ ⁻¹' E
    rwa [hpre]
  obtain ⟨W, hW, hzW, hWE⟩ :=
    exists_isAffineOpen_mem_and_subset (show σ z ∈ U ⊓ E' from ⟨hzU, hzE⟩)
  have hWE' : W ≤ U ⊓ E' := hWE
  refine ⟨W, hW, hzW, hWE'.trans inf_le_left, ?_⟩
  intro y hy
  have hyE : y ∈ σ ⁻¹' E := (hWE'.trans inf_le_right) hy
  rwa [hpre] at hyE

private theorem bijective_appTop_on_affine_chart {B : Type u} [CommRing B]
    {A S : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)}
    (hA : AbelianSchemePropertyBundle B f) (t : S ⟶ Spec (CommRingCat.of B))
    (U : S.Opens) (hU : IsAffineOpen U) :
    Function.Bijective ((pullback.snd f t ∣_ U).appTop.hom) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom t U
  let s := Scheme.TwoAffineOpenCover.specMap B Γ(S, U)
  let p := pullback.snd f s
  let q := pullback.snd f t
  have hp : Function.Bijective p.appTop.hom := by
    have hb := hA.bijective_algebraMap_sections_pullback Γ(S, U)
    let e := Scheme.ΓSpecIso Γ(S, U)
    have hpapp : p.appLE ⊤ ⊤ le_top = p.appTop :=
      (p.app_eq_appLE (U := ⊤)).symm
    change Function.Bijective (e.inv ≫ p.appLE ⊤ ⊤ le_top).hom at hb
    rw [hpapp] at hb
    have he : Function.Bijective e.hom.hom := ConcreteCategory.bijective_of_isIso e.hom
    have hc := hb.comp he
    change Function.Bijective (e.hom ≫ e.inv ≫ p.appTop).hom at hc
    rwa [e.hom_inv_id_assoc] at hc
  obtain ⟨a, ha, _⟩ :=
    Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom f t U hU
  have ha' : IsPullback a (p ≫ hU.isoSpec.inv) q U.ι :=
    ha.of_iso (Iso.refl _) (Iso.refl _) hU.isoSpec.symm (Iso.refl _)
      (by simp) (by change p ≫ hU.isoSpec.inv = 𝟙 _ ≫ p ≫ hU.isoSpec.inv
                    rw [Category.id_comp]) (by simp [q]) (by simp)
  have hq := (isPullback_morphismRestrict q U).flip
  let E := ha'.isoIsPullback _ _ hq
  have hE : E.inv ≫ p ≫ hU.isoSpec.inv = q ∣_ U := ha'.isoIsPullback_inv_snd _ _ hq
  haveI : IsIso hU.isoSpec.inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map hU.isoSpec.inv.op))
  haveI : IsIso E.inv.appTop := inferInstanceAs (IsIso (Scheme.Γ.map E.inv.op))
  have h₁ : Function.Bijective hU.isoSpec.inv.appTop.hom :=
    ConcreteCategory.bijective_of_isIso hU.isoSpec.inv.appTop
  have h₂ : Function.Bijective E.inv.appTop.hom :=
    ConcreteCategory.bijective_of_isIso E.inv.appTop
  rw [← hE, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  exact h₂.comp (hp.comp h₁)

private theorem unitsMap_surjective_appTop_of_square {Y X Y₀ X₀ : Scheme.{u}}
    {r : X₀ ⟶ X} {q₀ : X₀ ⟶ Y₀} {q : X ⟶ Y} {σ : Y₀ ⟶ Y}
    (h : r ≫ q = q₀ ≫ σ) (hΓ₀ : Function.Bijective q₀.appTop.hom)
    (hu : Function.Surjective (Units.map σ.appTop.hom.toMonoidHom)) :
    Function.Surjective (Units.map r.appTop.hom.toMonoidHom) := by
  let E := RingEquiv.ofBijective q₀.appTop.hom hΓ₀
  intro u
  obtain ⟨v, hv⟩ := hu (Units.mapEquiv E.symm.toMulEquiv u)
  refine ⟨Units.map q.appTop.hom.toMonoidHom v, Units.ext ?_⟩
  have hΓ : q.appTop ≫ r.appTop = σ.appTop ≫ q₀.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop h
  change (q.appTop ≫ r.appTop).hom (v : Γ(Y, ⊤)) = (u : Γ(X₀, ⊤))
  rw [hΓ]
  have hv' : σ.appTop.hom (v : Γ(Y, ⊤)) = E.symm (u : Γ(X₀, ⊤)) := congrArg Units.val hv
  change E (σ.appTop.hom (v : Γ(Y, ⊤))) = (u : Γ(X₀, ⊤))
  rw [hv', E.apply_symm_apply]

private theorem ker_sq_eq_bot_of_isPullback {X X₀ S S₀ : Scheme.{u}}
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    {p : X ⟶ S} {p₀ : X₀ ⟶ S₀} {r : X₀ ⟶ X} (h : IsPullback r p₀ p σ) :
    r.ker ^ 2 = ⊥ := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_pow,
    hσ, Scheme.IdealSheafData.comap_bot]

private theorem isIdealCoboundary_of_nsmul {X X₀ : Scheme.{u}} {r : X₀ ⟶ X}
    {I : Type u} {U : I → X.Opens} (z : OneCochain U) (m : ℕ)
    (hm : IsUnit (m : Γ(X, ⊤)))
    (h : IsIdealCoboundary r U (fun i j => m • z i j)) : IsIdealCoboundary r U z := by
  obtain ⟨v, hv⟩ := hm
  obtain ⟨s, hs, hval⟩ := h
  let a (V : X.Opens) := restrictSection (V := V) le_top (↑v⁻¹ : Γ(X, ⊤))
  have ha {V W : X.Opens} (hVW : V ≤ W) : restrictSection hVW (a W) = a V :=
    Scheme.Modules.GlueOfCocycle.rO_rO le_top hVW _
  have hm' (V : X.Opens) : a V * (m : Γ(X, V)) = 1 := by
    have hmul : (↑v⁻¹ : Γ(X, ⊤)) * (m : Γ(X, ⊤)) = 1 := by rw [← hv, Units.inv_mul]
    simpa only [a, map_mul, map_natCast, map_one] using
      congrArg (restrictSection (V := V) le_top) hmul
  refine ⟨fun i => a (U i) * s i, ?_, ?_⟩
  · intro i
    rw [map_mul, hs i, mul_zero]
  · intro i j
    have h' := congrArg (fun x : Γ(X, U i ⊓ U j) => a (U i ⊓ U j) * x) (hval i j)
    simpa only [nsmul_eq_mul, ← mul_assoc, hm', one_mul, mul_sub, map_mul, ha] using h'

#print axioms specMap_surjective_of_ker_sq_eq_bot
#print axioms specMap_ker_sq_eq_bot
#print axioms mulRight_compare
#print axioms exists_common_affine_chart
#print axioms bijective_appTop_on_affine_chart
#print axioms unitsMap_surjective_appTop_of_square
#print axioms ker_sq_eq_bot_of_isPullback
#print axioms isIdealCoboundary_of_nsmul

public theorem isInStabilizer_of_tensorPow_of_squareZero_aux
    {B C C₀ : Type u}
    [CommRing B] [IsNoetherianRing B] [CommRing C] [CommRing C₀]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (hA : AbelianSchemePropertyBundle B f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (m : ℕ) (hm : IsUnit (m : C)) (ψ : C →+* C₀)
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (t : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f)
    (hx : L.IsInStabilizer (M.tensorPow m) t x)
    (hx₀ : L.IsInStabilizer M (Spec.map (CommRingCat.ofHom ψ) ≫ t)
      ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by rw [Category.assoc, x.2]⟩) :
    L.IsInStabilizer M t x := by
  let σ := Spec.map (CommRingCat.ofHom ψ)
  let t₀ := σ ≫ t
  let x₀ := schemeHomOverComp σ rfl x
  let q := pullback.snd f t
  let q₀ := pullback.snd f t₀
  let r := pullback.map f t₀ f t (𝟙 A) σ (𝟙 _) (by simp) (by simp [t₀])
  have hr : r ≫ q = q₀ ≫ σ := by simp [r, q, q₀]
  have hfst : r ≫ pullback.fst f t = pullback.fst f t₀ := by simp [r]
  have htranslate : r ≫ L.mulRight t x = L.mulRight t₀ x₀ := mulRight_compare L t x σ
  have hpb : IsPullback r q₀ q σ := by
    exact IsPullback.of_right
      (hfst.symm ▸ (IsPullback.of_hasPullback f t₀)) hr (IsPullback.of_hasPullback f t)
  haveI : IsClosedImmersion σ :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ψ) hψ
  intro z
  obtain ⟨z₀, rfl⟩ := specMap_surjective_of_ker_sq_eq_bot ψ hψ hsq z
  obtain ⟨U, hzU, ⟨e⟩⟩ := hx (σ z₀)
  obtain ⟨V, hzV, ⟨e₀⟩⟩ := hx₀ z₀
  obtain ⟨W, hW, hzW, hWU, hWV⟩ := exists_common_affine_chart σ z₀ hzU hzV
  refine ⟨W, hzW, ?_⟩
  let j := (q ⁻¹ᵁ W).ι
  let j₀ := (q₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).ι
  have hpre : r ⁻¹ᵁ (q ⁻¹ᵁ W) = q₀ ⁻¹ᵁ (σ ⁻¹ᵁ W) :=
    congrArg (fun k : pullback f t₀ ⟶ Spec (CommRingCat.of C) => k ⁻¹ᵁ W) hr
  let rW := r.resLE (q ⁻¹ᵁ W) (q₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)) hpre.ge
  have hrW : rW ≫ j = j₀ ≫ r := Scheme.Hom.resLE_comp_ι ..
  have hpbW : IsPullback rW (q₀ ∣_ (σ ⁻¹ᵁ W)) (q ∣_ W) (σ ∣_ W) := by
    have hp := Scheme.Hom.isPullback_resLE hpb (US := W)
      (UT := σ ⁻¹ᵁ W) (UX := q ⁻¹ᵁ W) le_rfl le_rfl
      (show q₀ ⁻¹ᵁ (σ ⁻¹ᵁ W) = r ⁻¹ᵁ (q ⁻¹ᵁ W) ⊓ q₀ ⁻¹ᵁ (σ ⁻¹ᵁ W) by
        rw [hpre, inf_idem])
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using hp
  haveI : IsClosedImmersion (σ ∣_ W) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_morphismRestrict σ W).flip inferInstance
  haveI : IsClosedImmersion rW :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpbW.flip inferInstance
  have hσsq : σ.ker ^ 2 = ⊥ := specMap_ker_sq_eq_bot ψ hψ hsq
  have hσWsq : (σ ∣_ W).ker ^ 2 = ⊥ :=
    ker_sq_eq_bot_of_isPullback hσsq (isPullback_morphismRestrict σ W)
  have hrWsq : rW.ker ^ 2 = ⊥ := ker_sq_eq_bot_of_isPullback hσWsq hpbW
  have hW₀ : IsAffineOpen (σ ⁻¹ᵁ W) := hW.preimage σ
  have hΓ₀ : Function.Bijective ((q₀ ∣_ (σ ⁻¹ᵁ W)).appTop.hom) :=
    bijective_appTop_on_affine_chart hA t₀ (σ ⁻¹ᵁ W) hW₀
  haveI : IsAffine W.toScheme := hW
  have hu : Function.Surjective (Units.map rW.appTop.hom.toMonoidHom) :=
    unitsMap_surjective_appTop_of_square hpbW.w hΓ₀
      (affine_units_surjective (σ ∣_ W) hσWsq ⊤ (isAffineOpen_top _))
  let P := (Scheme.Modules.pullback (L.mulRight t x)).obj M
  let Q := (Scheme.Modules.pullback (pullback.fst f t)).obj M
  let P_W := (Scheme.Modules.pullback j).obj P
  let Q_W := (Scheme.Modules.pullback j).obj Q
  have hP : P_W.IsInvertible := (hM.pullback _).pullback _
  have hQ : Q_W.IsInvertible := (hM.pullback _).pullback _
  let powerComparison (g : pullback f t ⟶ A) :=
    (Scheme.Modules.pullback j).mapIso (Scheme.Modules.pullbackTensorPowIso g M m) ≪≫
      Scheme.Modules.pullbackTensorPowIso j ((Scheme.Modules.pullback g).obj M) m
  let epow : P_W.tensorPow m ≅ Q_W.tensorPow m :=
    (powerComparison (L.mulRight t x)).symm ≪≫
      Scheme.Modules.LocallyIsoOver.restrict hWU e ≪≫ powerComparison (pullback.fst f t)
  let ered : (Scheme.Modules.pullback rW).obj P_W ≅ (Scheme.Modules.pullback rW).obj Q_W :=
    pullbackRestrictedIso j j₀ rW r hrW _ _ htranslate M ≪≫
      Scheme.Modules.LocallyIsoOver.restrict hWV e₀ ≪≫
        (pullbackRestrictedIso j j₀ rW r hrW _ _ hfst M).symm
  obtain ⟨V, a, b, hV, ha, hb, he⟩ := exists_affineCover_matchingFrames rW hrWsq P_W Q_W hP hQ ered
  obtain ⟨cM, htM⟩ := exists_frameUnitCocycle a ha
  obtain ⟨cN, htN⟩ := exists_frameUnitCocycle b hb
  obtain ⟨c, hc⟩ := exists_ratioUnitCocycle cM cN
  have hred (i j : (q ⁻¹ᵁ W).toScheme) : (rW.app (V i ⊓ V j)).hom (c.u i j) = 1 := by
    let p := (rW.app (V i ⊓ V j)).hom
    have h := congrArg p (hc i j)
    rw [map_mul] at h
    have h' := app_eq_of_matchingFrames rW hb htM htN ered he i j
    exact ((cN.isUnit i j).map p).mul_right_cancel (h.trans (h'.trans (one_mul _).symm))
  obtain ⟨cM', cN', c', htM', htN', hc', hred', hscale⟩ :=
    squareZero_lineIso_obstruction_tensorPow rW hrWsq ha hb htM htN hc hred m
  have hpow := isIdealCoboundary_of_unitSurj_of_frameTransitions rW hrWsq hV
    (fun i => (ha i).tensorPowSection_monoidalV2 m) (fun i => (hb i).tensorPowSection_monoidalV2 m)
    htM' htN' hc' hred' hu epow
  have hscaled : IsIdealCoboundary rW V (fun i j => m • (c.u i j - 1)) := by
    have hz : (fun i j => c'.u i j - 1) = fun i j => m • (c.u i j - 1) := funext₂ hscale
    exact hz ▸ hpow
  let k := (Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ (j ≫ q).appTop
  have hunit : IsUnit (m : Γ((q ⁻¹ᵁ W).toScheme, ⊤)) := by
    simpa only [map_natCast] using hm.map k.hom
  have hzero := isIdealCoboundary_of_nsmul (fun i j => c.u i j - 1) m hunit hscaled
  obtain ⟨lift, _⟩ :=
    (isIdealCoboundary_iff_lift_of_matchingFrames rW hrWsq hV ha hb htM htN hc hred ered he).mp hzero
  exact ⟨lift⟩

#print axioms pullbackRestrictedIso

end HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZero
