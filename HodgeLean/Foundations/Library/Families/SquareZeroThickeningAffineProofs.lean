module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeLean.Foundations.Library.BaseChange.AffineCechAcyclicity
import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Program.SchoenCycleS3OpenConormal
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isIso_baseChangeHom_of_isOpenImmersion
import HodgeLean.Ported.Hironaka.Scheme.IdealSheaf.Derivative.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModulePresheafDCompD
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal

/-! Proof target for affineness under a square-zero thickening. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine

universe u

open HodgeLean.Foundations.Program
open scoped TensorProduct

private theorem surjective_of_squareZero {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i]
    (hsq : ∀ U : Y.affineOpens, i.ker.ideal U * i.ker.ideal U = ⊥) :
    Function.Surjective i := by
  intro y
  obtain ⟨U, hU, hy, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (U := ⊤) (x := y) (by trivial)
  let W : Y.affineOpens := ⟨U, hU⟩
  have hsupport : y ∈ i.ker.support := by
    apply (i.ker.mem_support_iff_of_mem (U := W) hy).2
    apply (Y.mem_zeroLocus_iff _ y).2
    intro a ha hya
    have hprod := Ideal.mul_mem_mul ha ha
    rw [hsq W] at hprod
    have ha2 : a * a = 0 := Ideal.mem_bot.mp hprod
    let g := Y.presheaf.germ U y hy
    have hg : IsNilpotent (g a) := ⟨2, by
      rw [pow_two, ← map_mul, ha2, map_zero]⟩
    exact hg.not_isUnit ((Y.mem_basicOpen a y hy).1 hya)
  change y ∈ (i.ker.support : Set Y) at hsupport
  rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq] at hsupport
  exact hsupport

private theorem isUnit_of_basicOpen_eq {Y : Scheme.{u}} {V : Y.Opens}
    (s : Γ(Y, V)) (h : Y.basicOpen s = V) : IsUnit s := by
  let r : op V ⟶ op (Y.basicOpen s) := (homOfLE (Y.basicOpen_le s)).op
  let e : op (Y.basicOpen s) ⟶ op V := eqToHom (congrArg op h)
  have hcomp : Y.presheaf.map r ≫ Y.presheaf.map e = 𝟙 _ := by
    rw [← Y.presheaf.map_comp, show r ≫ e = 𝟙 _ from Subsingleton.elim _ _,
      Y.presheaf.map_id]
  have hu : IsUnit (Y.presheaf.map r s) :=
    RingedSpace.isUnit_res_basicOpen Y.toLocallyRingedSpace.toRingedSpace s
  have himage := hu.map (Y.presheaf.map e).hom
  rwa [← CommRingCat.comp_apply, hcomp] at himage

private theorem isAffineOpen_of_preimage_of_app_surjective {Z Y : Scheme.{u}}
    (i : Z ⟶ Y) (hi : Function.Surjective i) (V : Y.Opens)
    (hV : IsAffineOpen (i ⁻¹ᵁ V)) (happ : Function.Surjective (i.app V)) :
    IsAffineOpen V := by
  let S : Set Γ(Y, V) := {s | ∃ U : Y.affineOpens, U.1 ≤ V ∧ Y.basicOpen s ≤ U.1}
  have hspan : Ideal.span ((i.app V).hom '' S) = ⊤ := by
    apply hV.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨U, hU, hzU, hUV⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (U := V) (x := i z) hz
    obtain ⟨t, htU, hzt⟩ := hV.exists_basicOpen_le
      (V := i ⁻¹ᵁ U) ⟨z, hzU⟩ hz
    obtain ⟨s, hs⟩ := happ t
    have hpre : i ⁻¹ᵁ Y.basicOpen s = Z.basicOpen t := by
      rw [Scheme.preimage_basicOpen, hs]
    have hsU : Y.basicOpen s ≤ U := by
      intro y hy
      obtain ⟨x, rfl⟩ := hi y
      have hx : x ∈ i ⁻¹ᵁ Y.basicOpen s := hy
      rw [hpre] at hx
      exact htU hx
    exact Opens.mem_iSup.mpr ⟨⟨t, s, ⟨⟨U, hU⟩, hUV, hsU⟩, hs⟩, hzt⟩
  rw [← Ideal.map_span] at hspan
  have hone : (1 : Γ(Z, i ⁻¹ᵁ V)) ∈ Ideal.map (i.app V).hom (Ideal.span S) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨s, hs, hsone⟩ := (Ideal.mem_map_iff_of_surjective _ happ).mp hone
  have hbasic : Y.basicOpen s = V := by
    apply le_antisymm (Y.basicOpen_le s)
    intro y hy
    obtain ⟨z, rfl⟩ := hi y
    change z ∈ i ⁻¹ᵁ Y.basicOpen s
    rw [Scheme.preimage_basicOpen, show i.app V s = 1 from hsone, Z.basicOpen_one]
    exact hy
  refine isAffineOpen_of_isAffineOpen_basicOpen V S ?_ ?_
  · exact Ideal.eq_top_of_isUnit_mem _ hs (isUnit_of_basicOpen_eq s hbasic)
  · rintro t ⟨U, hUV, htU⟩
    have hres := Y.basicOpen_res t (homOfLE hUV).op
    rw [inf_eq_right.mpr htU] at hres
    exact hres ▸ U.2.basicOpen _

private theorem appKer_sq_zero {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i]
    (hsq : ∀ U : Y.affineOpens, i.ker.ideal U * i.ker.ideal U = ⊥)
    (V : Y.Opens) : RingHom.ker (i.app V).hom * RingHom.ker (i.app V).hom = ⊥ := by
  apply le_antisymm _ bot_le
  refine Ideal.mul_le.mpr fun a ha b hb => Ideal.mem_bot.mpr ?_
  let W : {U : Y.affineOpens // U.1 ≤ V} → Y.Opens := fun U => U.1.1
  have hcover : V ≤ ⨆ U, W U := by
    intro y hy
    obtain ⟨U, hU, hyU, hUV⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
    exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUV⟩, hyU⟩
  apply Y.sheaf.eq_of_locally_eq' W V (fun U => homOfLE U.2) hcover
  intro U
  let r := Y.presheaf.map (homOfLE U.2).op
  have hres (s : Γ(Y, V)) (hs : s ∈ RingHom.ker (i.app V).hom) : r s ∈ i.ker.ideal U.1 := by
    rw [Scheme.Hom.ker_apply]
    change i.app (W U) (r s) = 0
    rw [← CommRingCat.comp_apply, i.naturality, CommRingCat.comp_apply,
      RingHom.mem_ker.mp hs, map_zero]
  have hprod := Ideal.mul_mem_mul (hres a ha) (hres b hb)
  rw [hsq U.1] at hprod
  change r (a * b) = r 0
  rw [map_mul, Ideal.mem_bot.mp hprod, map_zero]

private theorem app_surjective_of_restrict_appTop {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (V : Y.Opens) (h : Function.Surjective (i ∣_ V).appTop) :
    Function.Surjective (i.app V) := by
  have hcomp : (i ∣_ V).appTop ≫ (i ⁻¹ᵁ V).topIso.hom = V.topIso.hom ≫ i.app V := by
    rw [← Scheme.Hom.appLE_eq_app, morphismRestrict_appTop_comp_topIso_hom]
  have hs : Function.Surjective ((i ∣_ V).appTop ≫ (i ⁻¹ᵁ V).topIso.hom) :=
    (ConcreteCategory.bijective_of_isIso (i ⁻¹ᵁ V).topIso.hom).2.comp h
  rw [hcomp] at hs
  exact Function.Surjective.of_comp hs

private theorem isIso_quotient_scalar_unit {R : CommRingCat.{u}} (I : Ideal R)
    (hI : I * I = ⊥) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (Ideal.Quotient.mk I)).unit.app
      (ModuleCat.of R I)) := by
  let e := TensorProduct.quotTensorEquivQuotSMul I I
  have he (x : I) : e ((1 : R ⧸ I) ⊗ₜ[R] x) = I.toCotangent x := by
    change TensorProduct.quotTensorEquivQuotSMul I I
      ((Ideal.Quotient.mk I 1) ⊗ₜ[R] x) = I.toCotangent x
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
    rfl
  have hi : Function.Injective I.toCotangent := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' := (I.toCotangent_eq_zero x).mp (LinearMap.mem_ker.mp hx)
    rw [pow_two, hI] at hx'
    have hzero : x = 0 := Subtype.ext (Ideal.mem_bot.mp hx')
    rw [hzero]
    exact Submodule.zero_mem _
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (fun x : I => (1 : R ⧸ I) ⊗ₜ[R] x)
  refine ⟨fun x y hxy => hi ((he x).symm.trans ((congrArg e hxy).trans (he y))), ?_⟩
  intro t
  obtain ⟨x, hx⟩ := I.toCotangent_surjective (e t)
  exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem isIso_fromTildeGamma_of_iso {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    (e : M ≅ N) (hN : IsIso N.fromTildeΓ) : IsIso M.fromTildeΓ :=
  isIso_fromTildeΓ_iff.mpr ((isIso_fromTildeΓ_iff.mp hN).ofIso e.symm)

private theorem isIso_tilde_quotient_unit {R : CommRingCat.{u}} (I : Ideal R)
    (hI : I * I = ⊥) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app
        (tilde (ModuleCat.of R I))) := by
  let S := CommRingCat.of (R ⧸ I)
  let f : R ⟶ S := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let M := ModuleCat.of R I
  let P := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  let T := tilde.adjunction (R := R)
  let E := ModuleCat.extendRestrictScalarsAdj.{u, u, u} f.hom
  let e := s2e_affinePushforwardGammaIso f
  let A := (T.comp P).ofNatIsoRight e
  let B := E.comp (tilde.adjunction (R := S))
  let G := moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars f.hom
  haveI : IsIso (E.unit.app M) := isIso_quotient_scalar_unit I hI
  haveI : IsIso (B.unit.app M) := by
    change IsIso ((E.comp (tilde.adjunction (R := S))).unit.app M)
    rw [Adjunction.comp_unit_app]
    change IsIso (E.unit.app M ≫ (ModuleCat.restrictScalars f.hom).map
      ((tilde.toTildeΓNatIso (R := S)).hom.app ((ModuleCat.extendScalars f.hom).obj M)))
    infer_instance
  let a := A.leftAdjointUniq B
  haveI : IsIso (A.unit.app M ≫ G.map (a.hom.app M)) := by
    rw [Adjunction.unit_leftAdjointUniq_hom_app A B]
    infer_instance
  haveI : IsIso (A.unit.app M) := IsIso.of_isIso_comp_right _ (G.map (a.hom.app M))
  have hA : A.unit.app M = (T.comp P).unit.app M ≫ e.hom.app _ := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_id]
  haveI : IsIso ((T.comp P).unit.app M ≫ e.hom.app _) := by
    rw [← hA]
    infer_instance
  have hComp : IsIso ((T.comp P).unit.app M) := IsIso.of_isIso_comp_right _ (e.hom.app _)
  let v := P.unit.app (tilde M)
  have hv : (T.comp P).unit.app M = T.unit.app M ≫ moduleSpecΓFunctor.map v :=
    Adjunction.comp_unit_app T P M
  have hUnit : IsIso (T.unit.app M) := inferInstanceAs (IsIso ((tilde.toTildeΓNatIso).hom.app M))
  have hUnitComp : IsIso (T.unit.app M ≫ moduleSpecΓFunctor.map v) := hv ▸ hComp
  letI hSections : IsIso (moduleSpecΓFunctor.map v) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ (T.unit.app M) (moduleSpecΓFunctor.map v) hUnit hUnitComp
  let Q := Scheme.Modules.pushforward (Spec.map f)
  let N := (ModuleCat.extendScalars f.hom).obj M
  let W := (Scheme.Modules.pullback (Spec.map f) ⋙ Q).obj (tilde M)
  have hQ : IsIso ((Q.obj (tilde N)).fromTildeΓ) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).2
      (isLocalizing_pushforward_of_isLocalizing f (isLocalizing_tilde N))
  have hW : IsIso (T.counit.app W) := isIso_fromTildeGamma_of_iso (Q.mapIso (a.app M)) hQ
  have hTilde : IsIso (T.counit.app (tilde M)) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).2 (isLocalizing_tilde M)
  have hc : (tilde.functor R).map (moduleSpecΓFunctor.map v) ≫ T.counit.app W =
      T.counit.app (tilde M) ≫ v := by
    change (moduleSpecΓFunctor ⋙ tilde.functor R).map v ≫ T.counit.app W =
      T.counit.app (tilde M) ≫ (𝟭 (Spec R).Modules).map v
    exact T.counit.naturality v
  have hCounitComp : IsIso ((tilde.functor R).map (moduleSpecΓFunctor.map v) ≫ T.counit.app W) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstanceAs (IsIso ((tilde.functor R).map
      (moduleSpecΓFunctor.map v)))) hW
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (T.counit.app (tilde M)) v hTilde (hc ▸ hCounitComp)

private theorem isIso_ideal_quotient_unit {R : CommRingCat.{u}} (I : Ideal R)
    (hI : I * I = ⊥) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app
        (s2c_idealModule (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))) := by
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let e := s2e_affineQuotientIdealModuleIso I
  haveI : IsIso (adj.unit.app (tilde (ModuleCat.of R I))) := isIso_tilde_quotient_unit I hI
  haveI : IsIso (adj.unit.app (s2c_idealModule f) ≫
      (Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).map e.hom) := by
    rw [← adj.unit.naturality e.hom]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).map e.hom)

private theorem isIso_pullback_unit_iff {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X' ⟶ X} {j : Y' ⟶ Y}
    [IsOpenImmersion j] (sq : IsPullback g f' f j) (M : Y.Modules) :
    IsIso ((Scheme.Modules.pullback j).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)) ↔
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f').unit.app
      ((Scheme.Modules.pullback j).obj M)) := by
  let P := Scheme.Modules.pullback j
  let a := P.map ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
  let b := (Scheme.Modules.pullbackPushforwardAdjunction f').unit.app (P.obj M)
  let c := Scheme.Modules.baseChangeHom sq.w ((Scheme.Modules.pullback f).obj M)
  let e := Scheme.Modules.pullbackComp f' j ≪≫ Scheme.Modules.pullbackCongr sq.w.symm ≪≫
    (Scheme.Modules.pullbackComp g f).symm
  let d := (Scheme.Modules.pushforward f').map (e.hom.app M)
  haveI : IsIso c := Scheme.Modules.isIso_baseChangeHom_of_isOpenImmersion sq _
  haveI : IsIso d := inferInstanceAs (IsIso ((Scheme.Modules.pushforward f').map (e.hom.app M)))
  have h : a ≫ c = b ≫ d := Scheme.Modules.unit_baseChangeHom sq.w M
  constructor
  · intro ha
    letI : IsIso a := ha
    haveI : IsIso (b ≫ d) := h ▸ (inferInstance : IsIso (a ≫ c))
    exact IsIso.of_isIso_comp_right b d
  · intro hb
    letI : IsIso b := hb
    haveI : IsIso (a ≫ c) := h.symm ▸ (inferInstance : IsIso (b ≫ d))
    exact IsIso.of_isIso_comp_right a c

private theorem isIso_unit_of_iso {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules}
    (e : M ≅ N) (hM : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) := by
  let P := Scheme.Modules.pullbackPushforwardAdjunction f
  letI : IsIso (P.unit.app M) := hM
  have hn : e.hom ≫ P.unit.app N =
      P.unit.app M ≫ (Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).map e.hom :=
    P.unit.naturality e.hom
  haveI : IsIso (e.hom ≫ P.unit.app N) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_left e.hom (P.unit.app N)

private theorem exists_affine_quotient_square {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (hf : Function.Surjective f.appTop) :
    let R := Γ(Y, ⊤)
    let I := RingHom.ker f.appTop.hom
    ∃ g : X ⟶ Spec (CommRingCat.of (R ⧸ I)), IsIso g ∧
      IsPullback g f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) Y.isoSpec.hom := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker f.appTop.hom))
  let e := (RingHom.quotientKerEquivOfSurjective (f := f.appTop.hom) hf).toCommRingCatIso
  let g := X.isoSpec.hom ≫ Spec.map e.hom
  have hq : q ≫ e.hom = f.appTop := by
    exact CommRingCat.hom_ext (RingHom.ext fun x =>
      RingHom.quotientKerEquivOfSurjective_apply_mk (f := f.appTop.hom) hf x)
  have h : g ≫ Spec.map q = f ≫ Y.isoSpec.hom := by
    change (X.isoSpec.hom ≫ Spec.map e.hom) ≫ Spec.map q = f ≫ Y.isoSpec.hom
    rw [Category.assoc, ← Spec.map_comp, hq]
    exact Scheme.isoSpec_hom_naturality f
  haveI : IsIso g := inferInstanceAs (IsIso (X.isoSpec.hom ≫ Spec.map e.hom))
  exact ⟨g, inferInstance, IsPullback.of_horiz_isIso ⟨h⟩⟩

private theorem isIso_unit_to_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  let F : CommRingCat.{u} ⥤ AddCommGrpCat.{u} := forget₂ _ RingCat.{u} ⋙ forget₂ _ _
  change IsIso (F.map (f.app U))
  exact F.map_isIso (f.app U)

private theorem unit_to_pushforward_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward g).map
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (SheafOfModules.unit X.ringCatSheaf) =
    SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change f.app (g ⁻¹ᵁ U.unop) (g.app U.unop r) = (f ≫ g).app U.unop r
  exact congrArg (fun q => q r) (Scheme.Hom.comp_app f g U.unop).symm

private noncomputable def idealModuleSourceIso {X' X Y : Scheme.{u}}
    (g : X' ⟶ X) [IsIso g] (f : X ⟶ Y) :
    s2c_idealModule (g ≫ f) ≅ s2c_idealModule f := by
  let α := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let β := SheafOfModules.unitToPushforwardObjUnit (g ≫ f).toRingCatSheafHom
  let γ := SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  letI : IsIso γ := isIso_unit_to_pushforward g
  let e := (Scheme.Modules.pushforwardComp g f).symm.app (SheafOfModules.unit X'.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforward f).mapIso (asIso γ).symm
  refine kernel.mapIso β α (Iso.refl _) e ?_
  have hc : α ≫ e.inv = β := unit_to_pushforward_comp g f
  exact ((Iso.eq_comp_inv e).mp hc.symm).trans (Category.id_comp α).symm

private noncomputable def idealModuleIsoOfIsoSquare {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (g : X' ⟶ X) (j : Y' ⟶ Y)
    [IsIso g] [IsIso j] (h : g ≫ f = f' ≫ j) :
    (Scheme.Modules.pullback j).obj (s2c_idealModule f) ≅ s2c_idealModule f' := by
  let P := Scheme.Modules.pullback j
  let Q := Scheme.Modules.pushforward j
  let α := SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom
  let β := SheafOfModules.unitToPushforwardObjUnit (f' ≫ j).toRingCatSheafHom
  let γ := SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  letI : IsIso γ := isIso_unit_to_pushforward j
  have eg : s2c_idealModule (g ≫ f) ≅ s2c_idealModule f := idealModuleSourceIso g f
  have he : s2c_idealModule (g ≫ f) = s2c_idealModule (f' ≫ j) :=
    congrArg (fun k : X' ⟶ Y => s2c_idealModule k) h
  have ej : Q.obj (s2c_idealModule f') ≅ s2c_idealModule (f' ≫ j) := by
    let d := (Scheme.Modules.pushforwardComp f' j).app (SheafOfModules.unit X'.ringCatSheaf)
    have hc : γ ≫ Q.map α ≫ d.hom = β := unit_to_pushforward_comp f' j
    exact PreservesKernel.iso Q α ≪≫ kernel.mapIso (Q.map α) β (asIso γ).symm d
      ((Iso.inv_comp_eq (asIso γ)).mpr hc.symm).symm
  let c : Q ⋙ P ≅ 𝟭 Y'.Modules :=
    Functor.isoWhiskerLeft Q (Scheme.Modules.restrictFunctorIsoPullback j).symm ≪≫
      Scheme.Modules.restrictFunctorAdjCounitIso j
  exact P.mapIso (eg.symm ≪≫ eqToIso he ≪≫ ej.symm) ≪≫ c.app (s2c_idealModule f')

private theorem isIso_ideal_unit_of_iso_square {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X' ⟶ X} {j : Y' ⟶ Y}
    [IsIso g] [IsIso j] (sq : IsPullback g f' f j)
    (h : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (s2c_idealModule f))) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f').unit.app
      (s2c_idealModule f')) := by
  let M := s2c_idealModule f
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  letI : IsIso a := h
  have ha : IsIso ((Scheme.Modules.pullback j).map a) := (Scheme.Modules.pullback j).map_isIso a
  have hp := (isIso_pullback_unit_iff sq M).mp ha
  exact isIso_unit_of_iso f' (idealModuleIsoOfIsoSquare g j sq.w) hp

private theorem isIso_affine_ideal_unit {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (hf : Function.Surjective f.appTop)
    (hI : RingHom.ker f.appTop.hom * RingHom.ker f.appTop.hom = ⊥) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (s2c_idealModule f)) := by
  obtain ⟨g, hg, sq⟩ := exists_affine_quotient_square f hf
  letI : IsIso g := hg
  exact isIso_ideal_unit_of_iso_square sq (isIso_ideal_quotient_unit _ hI)

private theorem isIso_pullback_ideal_unit_of_restrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) (U : Y.Opens)
    (hU : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app
      (s2c_idealModule (f ∣_ U)))) :
    IsIso ((Scheme.Modules.pullback U.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (s2c_idealModule f))) := by
  let M := s2c_idealModule f
  let e := ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫
    s2e_restrictIdealModuleIso f U
  exact (isIso_pullback_unit_iff (isPullback_morphismRestrict f U).flip M).mpr
    (isIso_unit_of_iso (f ∣_ U) e.symm hU)

private theorem isIso_of_affine_pullback {Y : Scheme.{u}} {M N : Y.Modules} (a : M ⟶ N)
    (ha : ∀ U : Y.affineOpens, IsIso ((Scheme.Modules.pullback U.1.ι).map a)) :
    IsIso a := by
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  haveI : IsIso (F.map a) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun U : Y.affineOpens => U.1)
      (by simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using Y.isBasis_affineOpens)
    intro U
    have h := (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.1.ι) a).mpr (ha U)
    have ht := Scheme.Modules.Hom.isIso_iff_isIso_app.mp h (⊤ : U.1.toScheme.Opens)
    change IsIso (a.app (U.1.ι ''ᵁ ⊤)) at ht
    rw [U.1.ι_image_top] at ht
    exact ht
  haveI : IsIso ((Scheme.Modules.toPresheaf Y).map a) :=
    (sheafToPresheaf _ _).map_isIso (F.map a)
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf Y)

private theorem isIso_ideal_unit_of_squareZero {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f]
    (hsq : ∀ U : Y.affineOpens, f.ker.ideal U * f.ker.ideal U = ⊥) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (s2c_idealModule f)) := by
  apply isIso_of_affine_pullback
  intro U
  apply isIso_pullback_ideal_unit_of_restrict
  letI : IsAffine U.1.toScheme := U.2
  obtain ⟨hX, hf⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (f := f ∣_ U.1)
  letI := hX
  refine isIso_affine_ideal_unit (f ∣_ U.1) hf (appKer_sq_zero (f ∣_ U.1) ?_ ⊤)
  intro W
  rw [Scheme.ker_morphismRestrict_ideal]
  exact hsq ⟨U.1.ι ''ᵁ W, W.2.image_of_isOpenImmersion _⟩

private noncomputable def idealModuleSectionsEquiv {X Y : Scheme.{u}}
    (f : X ⟶ Y) (U : Y.Opens) :
    Γ(s2c_idealModule f, U) ≃ₗ[Γ(Y, U)] RingHom.ker (f.app U).hom := by
  let α := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let F := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  let : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact (PreservesKernel.iso F α ≪≫ ModuleCat.kernelIsoKer (F.map α)).toLinearEquiv

private theorem idealModuleSectionsEquiv_coe {X Y : Scheme.{u}}
    (f : X ⟶ Y) (U : Y.Opens) (x : Γ(s2c_idealModule f, U)) :
    (idealModuleSectionsEquiv f U x : Γ(Y, U)) =
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        f.toRingCatSheafHom)).val.app (op U) x := by
  let α := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let F := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  let : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have he : (PreservesKernel.iso F α).hom ≫
      (ModuleCat.kernelIsoKer (F.map α)).hom ≫
        ModuleCat.ofHom (F.map α).hom.ker.subtype = F.map (kernel.ι α) := by
    rw [ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom,
      kernelComparison_comp_ι]
  exact congrArg (fun g => g x) he

private noncomputable def conormalSectionsEquiv {X Y : Scheme.{u}}
    (f : X ⟶ Y) (e : (Scheme.Modules.pushforward f).obj (s2c_conormal f) ≅ s2c_idealModule f)
    (U : Y.Opens) :
    Γ(s2c_conormal f, f ⁻¹ᵁ U) ≃+ RingHom.ker (f.app U).hom :=
  (AddEquiv.ofBijective (e.hom.app U).hom
    (ConcreteCategory.bijective_of_isIso (e.hom.app U))).trans
    (idealModuleSectionsEquiv f U).toAddEquiv

private theorem conormalSectionsEquiv_restrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) (e : (Scheme.Modules.pushforward f).obj (s2c_conormal f) ≅ s2c_idealModule f)
    {U W : Y.Opens} (h : W ≤ U) (x : Γ(s2c_conormal f, f ⁻¹ᵁ U)) :
    (conormalSectionsEquiv f e W
      ((s2c_conormal f).presheaf.map ((Opens.map f.base).map (homOfLE h)).op x) : Γ(Y, W)) =
      Y.presheaf.map (homOfLE h).op (conormalSectionsEquiv f e U x) := by
  let β := e.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  let r := (s2c_conormal f).presheaf.map ((Opens.map f.base).map (homOfLE h)).op
  change (idealModuleSectionsEquiv f W (e.hom.app W (r x)) : Γ(Y, W)) =
    Y.presheaf.map (homOfLE h).op (idealModuleSectionsEquiv f U (e.hom.app U x))
  rw [idealModuleSectionsEquiv_coe, idealModuleSectionsEquiv_coe]
  exact congrArg (fun g => g x) (β.mapPresheaf.naturality (homOfLE h).op)

section Cech

open Scheme.Modules OModulePresheaf
open scoped MonoidalCategory

private noncomputable def conormalCochainToKernel {B : Type u} [CommRing B] {Y : Scheme.{u}}
    (j : Spec (.of B) ⟶ Y) [IsAffineHom j]
    (e : (pushforward j).obj (s2c_conormal j) ≅ s2c_idealModule j)
    (K : Y.OrderedAffineCover) {q : ℕ} (s : K.Idx q) :
    (toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)).obj
      ((K.affinePullback j).inter s) ≃+ RingHom.ker (j.app (K.inter s)).hom :=
  ((toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)).resEq
    (K.affinePullback_inter j s)).toAddEquiv.trans (conormalSectionsEquiv j e (K.inter s))

private noncomputable def conormalCochainInclusion {B : Type u} [CommRing B] {Y : Scheme.{u}}
    (j : Spec (.of B) ⟶ Y) [IsAffineHom j]
    (e : (pushforward j).obj (s2c_conormal j) ≅ s2c_idealModule j)
    (K : Y.OrderedAffineCover) (q : ℕ) :
    (toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)).cochain
      (K.affinePullback j) q →+
      (toOModulePresheaf Y.toSpecΓ (𝟙_ Y.Modules)).cochain K q where
  toFun c s := (conormalCochainToKernel j e K s (c s) : Γ(Y, K.inter s))
  map_zero' := funext fun s => congrArg Subtype.val (map_zero (conormalCochainToKernel j e K s))
  map_add' c b := funext fun s =>
    congrArg Subtype.val (map_add (conormalCochainToKernel j e K s) (c s) (b s))

private theorem conormalCochainInclusion_d {B : Type u} [CommRing B] {Y : Scheme.{u}}
    (j : Spec (.of B) ⟶ Y) [IsAffineHom j]
    (e : (pushforward j).obj (s2c_conormal j) ≅ s2c_idealModule j)
    (K : Y.OrderedAffineCover) (q : ℕ)
    (c : (toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)).cochain
      (K.affinePullback j) q) :
    conormalCochainInclusion j e K (q + 1)
      ((toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)).d (K.affinePullback j) q c) =
    (toOModulePresheaf Y.toSpecΓ (𝟙_ Y.Modules)).d K q (conormalCochainInclusion j e K q c) := by
  let F := toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)
  let G := toOModulePresheaf Y.toSpecΓ (𝟙_ Y.Modules)
  funext s
  let s' : (K.affinePullback j).Idx (q + 1) := s
  let a : F.obj ((K.affinePullback j).inter s') →+ G.obj (K.inter s) :=
    (RingHom.ker (j.app (K.inter s)).hom).subtype.toAddMonoidHom.comp
      (conormalCochainToKernel j e K s).toAddMonoidHom
  change a (F.d (K.affinePullback j) q c s') =
    G.d K q (conormalCochainInclusion j e K q c) s
  rw [F.d_apply (K.affinePullback j) q c s', map_sum, G.d_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  apply congrArg (fun x : G.obj (K.inter s) => (-1 : ℤ) ^ (k : ℕ) • x)
  let t := K.face s k
  let t' := (K.affinePullback j).face s' k
  let x := c t'
  let h := K.inter_le_inter_face s k
  let hp : j ⁻¹ᵁ K.inter s ≤ j ⁻¹ᵁ K.inter t := j.preimage_mono h
  let hs := (K.affinePullback_inter j s).ge
  let ht : j ⁻¹ᵁ K.inter t ≤ (K.affinePullback j).inter t' :=
    (K.affinePullback_inter j t).ge
  let hf := (K.affinePullback j).inter_le_inter_face s' k
  have heq : F.res hs (F.res hf x) = F.res hp (F.res ht x) :=
    (F.res_res hs hf x).trans (F.res_res hp ht x).symm
  change (conormalSectionsEquiv j e (K.inter s)
      (F.res hs (F.res hf x)) : Γ(Y, K.inter s)) =
    Y.presheaf.map (homOfLE h).op
      (conormalSectionsEquiv j e (K.inter t) (F.res ht x))
  exact (congrArg (fun a : F.obj (j ⁻¹ᵁ K.inter s) =>
    (conormalSectionsEquiv j e (K.inter s) a : Γ(Y, K.inter s))) heq).trans
      (conormalSectionsEquiv_restrict j e h (F.res ht x))

private theorem appTop_surjective_of_squareZero {B : Type u} [CommRing B] {Y : Scheme.{u}}
    (j : Spec (.of B) ⟶ Y) [IsClosedImmersion j]
    (hj : ∀ U : Y.affineOpens, j.ker.ideal U * j.ker.ideal U = ⊥) :
    Function.Surjective j.appTop := by
  classical
  letI : CompactSpace Y := Function.Surjective.compactSpace j.continuous
    (surjective_of_squareZero j hj)
  obtain ⟨K⟩ : Nonempty Y.OrderedAffineCover := by
    obtain ⟨S, hS, hfin, htop⟩ := Y.isBasis_affineOpens.exists_finite_of_isCompact
      (U := ⊤) (isCompact_univ (X := Y))
    letI := hfin.fintype
    let e := Fintype.equivFin S
    exact ⟨{
      ι := S
      instLinearOrder := LinearOrder.lift' e e.injective
      U := Subtype.val
      isAffineOpen := fun i => hS i.property
      iSup_eq_top := by
        apply top_unique
        rw [htop]
        exact sSup_le fun U hU => le_iSup (fun i : S => i.val) ⟨U, hU⟩ }⟩
  let P := (pushforward j).obj (𝟙_ (Spec (.of B)).Modules)
  let α : (𝟙_ Y.Modules) ⟶ P := SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  letI : (𝟙_ (Spec (.of B)).Modules).IsQuasicoherent := isQuasicoherent_unit_module _
  letI : (𝟙_ Y.Modules).IsQuasicoherent := isQuasicoherent_unit_module Y
  letI : P.IsQuasicoherent := isQuasicoherent_affinePushforward j (𝟙_ (Spec (.of B)).Modules)
  letI : (s2c_idealModule j).IsQuasicoherent := isQuasicoherent_kernel α
  letI : (s2c_conormal j).IsQuasicoherent :=
    HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs.pullback_isQuasicoherent
      j (s2c_idealModule j)
  letI := isIso_ideal_unit_of_squareZero j hj
  let e := (asIso ((pullbackPushforwardAdjunction j).unit.app (s2c_idealModule j))).symm
  let F := toOModulePresheaf (𝟙 (Spec (.of B))) (s2c_conormal j)
  let G := toOModulePresheaf Y.toSpecΓ (𝟙_ Y.Modules)
  let H := toOModulePresheaf Y.toSpecΓ P
  let φ : Hom G H := toOModulePresheafHom Y.toSpecΓ α
  let inc (q : ℕ) : F.cochain (K.affinePullback j) q →+ G.cochain K q :=
    conormalCochainInclusion j e K q
  let proj (q : ℕ) : G.cochain K q →ₗ[Γ(Y, ⊤)] H.cochain K q :=
    LinearMap.pi fun s => (φ.app (K.inter s)).comp (LinearMap.proj s)
  have proj_d (q : ℕ) (c : G.cochain K q) :
      proj (q + 1) (G.d K q c) = H.d K q (proj q c) := by
    funext s
    change φ.app (K.inter s) (G.d K q c s) = H.d K q (proj q c) s
    rw [G.d_apply, map_sum, H.d_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul, φ.naturality_apply]
    rfl
  have inc_injective (q : ℕ) : Function.Injective (inc q) := by
    intro a b hab
    funext s
    apply (conormalCochainToKernel j e K s).injective
    apply Subtype.ext
    exact congrFun hab s
  intro t
  let T := toOrderedH0 Y.toSpecΓ P K t
  have hlocal (s : K.Idx 0) : ∃ a : G.obj (K.inter s), φ.app (K.inter s) a = T.val s := by
    change ∃ a : Γ(Y, K.inter s), j.app (K.inter s) a = T.val s
    have haff : IsAffineOpen (K.inter s) := by
      rw [K.vertex_unique s, K.vertex_inter]
      exact K.isAffineOpen (s.val 0)
    letI : IsAffine (K.inter s).toScheme := haff
    exact app_surjective_of_restrict_appTop j (K.inter s)
      (IsClosedImmersion.isAffine_surjective_of_isAffine (f := j ∣_ K.inter s)).2 (T.val s)
  choose c hc using hlocal
  have hproj : proj 0 c = T.val := funext hc
  have hcoc : proj 1 (G.d K 0 c) = 0 := by
    rw [proj_d, hproj]
    exact T.property
  let z : F.cochain (K.affinePullback j) 1 := fun s =>
    (conormalCochainToKernel j e K s).symm
      ⟨G.d K 0 c s, RingHom.mem_ker.mpr (congrFun hcoc s)⟩
  have hz : inc 1 z = G.d K 0 c := by
    funext s
    exact congrArg Subtype.val ((conormalCochainToKernel j e K s).apply_symm_apply
      ⟨G.d K 0 c s, RingHom.mem_ker.mpr (congrFun hcoc s)⟩)
  have hclosed : F.d (K.affinePullback j) 1 z = 0 := by
    apply inc_injective 2
    calc
      inc 2 (F.d (K.affinePullback j) 1 z) = G.d K 1 (inc 1 z) :=
        conormalCochainInclusion_d j e K 1 z
      _ = 0 := hz ▸ DFunLike.congr_fun (G.d_comp_d K 0) c
      _ = inc 2 0 := (map_zero _).symm
  obtain ⟨b, hb⟩ := affine_orderedCech_cocycle_is_boundary B (s2c_conormal j)
    (K.affinePullback j) 0 z hclosed
  let c' := c - inc 0 b
  have hclosed' : G.d K 0 c' = 0 := by
    have hdb : G.d K 0 (inc 0 b) = inc 1 z :=
      (conormalCochainInclusion_d j e K 0 b).symm.trans (congrArg (inc 1) hb)
    change G.d K 0 (c - inc 0 b) = 0
    rw [map_sub, hdb, hz, sub_self]
  obtain ⟨a, ha⟩ := (toOrderedH0_bijective Y.toSpecΓ (𝟙_ Y.Modules) K).2
    ⟨c', hclosed'⟩
  refine ⟨a, ?_⟩
  apply (toOrderedH0_bijective Y.toSpecΓ P K).1
  apply Subtype.ext
  funext s
  change H.res le_top (φ.app ⊤ a) = T.val s
  refine (φ.naturality_apply (le_top : K.inter s ≤ ⊤) a).symm.trans ?_
  have hav : G.res le_top a = c' s := congrFun (congrArg Subtype.val ha) s
  rw [hav]
  change φ.app (K.inter s) (c s - inc 0 b s) = T.val s
  rw [map_sub, hc]
  have hzero : φ.app (K.inter s) (inc 0 b s) = 0 :=
    (conormalCochainToKernel j e K s (b s)).property
  rw [hzero, sub_zero]

end Cech

#print axioms surjective_of_squareZero
#print axioms isUnit_of_basicOpen_eq
#print axioms isAffineOpen_of_preimage_of_app_surjective
#print axioms appKer_sq_zero
#print axioms app_surjective_of_restrict_appTop
#print axioms isIso_quotient_scalar_unit
#print axioms isIso_fromTildeGamma_of_iso
#print axioms isIso_tilde_quotient_unit
#print axioms isIso_ideal_quotient_unit
#print axioms isIso_pullback_unit_iff
#print axioms isIso_unit_of_iso
#print axioms exists_affine_quotient_square
#print axioms isIso_unit_to_pushforward
#print axioms unit_to_pushforward_comp
#print axioms idealModuleSourceIso
#print axioms idealModuleIsoOfIsoSquare
#print axioms isIso_ideal_unit_of_iso_square
#print axioms isIso_affine_ideal_unit
#print axioms isIso_pullback_ideal_unit_of_restrict
#print axioms isIso_of_affine_pullback
#print axioms isIso_ideal_unit_of_squareZero
#print axioms idealModuleSectionsEquiv
#print axioms idealModuleSectionsEquiv_coe
#print axioms conormalSectionsEquiv
#print axioms conormalSectionsEquiv_restrict
#print axioms conormalCochainToKernel
#print axioms conormalCochainInclusion
#print axioms conormalCochainInclusion_d
#print axioms appTop_surjective_of_squareZero

public section

theorem isAffineOpen_iff_preimage_of_squareZero_aux {Z Y : Scheme.{u}}
    (i : Z ⟶ Y) [IsClosedImmersion i]
    (hsq : ∀ U : Y.affineOpens, i.ker.ideal U * i.ker.ideal U = ⊥)
    (V : Y.Opens) : IsAffineOpen V ↔ IsAffineOpen (i ⁻¹ᵁ V) := by
  refine ⟨fun hV => hV.preimage i, fun hV => ?_⟩
  apply isAffineOpen_of_preimage_of_app_surjective i (surjective_of_squareZero i hsq) V hV
  apply app_surjective_of_restrict_appTop
  letI hZ : IsAffine (i ⁻¹ᵁ V).toScheme := hV
  let e := (i ⁻¹ᵁ V).toScheme.isoSpec
  let j := e.inv ≫ (i ∣_ V)
  have hjClosed : IsClosedImmersion j :=
    inferInstanceAs (IsClosedImmersion (e.inv ≫ (i ∣_ V)))
  have hj (W : V.toScheme.affineOpens) : j.ker.ideal W * j.ker.ideal W = ⊥ := by
    change (e.inv ≫ (i ∣_ V)).ker.ideal W * (e.inv ≫ (i ∣_ V)).ker.ideal W = ⊥
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.ker_morphismRestrict_ideal]
    exact hsq ⟨V.ι ''ᵁ W, W.2.image_of_isOpenImmersion _⟩
  have hsurj : Function.Surjective j.appTop :=
    @appTop_surjective_of_squareZero Γ((i ⁻¹ᵁ V).toScheme, ⊤) _ V.toScheme j hjClosed hj
  rw [show j.appTop = (i ∣_ V).appTop ≫ e.inv.appTop from Scheme.Hom.comp_appTop ..] at hsurj
  intro t
  obtain ⟨s, hs⟩ := hsurj (e.inv.appTop t)
  haveI : IsIso e.inv.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.inv.op))
  exact ⟨s, (ConcreteCategory.bijective_of_isIso e.inv.appTop).1 hs⟩

#print axioms isAffineOpen_iff_preimage_of_squareZero_aux

end

end HodgeLean.Foundations.Library.Families.SquareZeroThickeningAffine
