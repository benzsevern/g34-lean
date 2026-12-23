module

public import HodgeLean.Foundations.Library.Hilbert.UniformFieldDegreeSections
public import HodgeLean.Foundations.Library.Hilbert.UniformHilbertDegreeAssembly
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotient
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotient
import HodgeLean.Foundations.Library.Hilbert.HilbertTwistKernelGeneration
import HodgeLean.Foundations.Library.Hilbert.HilbertKernelEvaluation
import HodgeLean.Foundations.Library.Hilbert.HilbertTwistCechVanishing
import HodgeLean.Foundations.Program.G32Native.PairedConormalGlobalSectionLift
import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartTensor
import HodgeLean.Foundations.Library.BaseChange.OpenSectionUnit
import HodgeLean.Foundations.Library.BaseChange.PushforwardSections
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeSchemeRestriction
import HodgeLean.Ported.Hironaka.Scheme.Modules.Sections
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Proof targets for the relative Hilbert twist

Implication from a flat fixed-polynomial family in complex projective space over an
affine locally Noetherian base, in degrees depending only on the polynomial and
ambient dimension. The quotient comparison allows any scheme over that base.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)
open Opposite TopologicalSpace
open scoped TensorProduct
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)

namespace HodgeLean.Foundations.Library.Hilbert

open Scheme.Modules (pushforward pullbackComp pullbackCongr restrictFunctorIsoPullback
  pullbackPushforwardAdjunction
  toOModulePresheaf toOModulePresheafHom sectionModuleOverBase isFiniteType_restrictFunctor
  cech_HSucc_subsingleton_of_pullback_iso pushforward_isQuasicoherent_of_qcqs)
open HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

private theorem flat_sections_of_iso_pullback {R : Type} [CommRing R]
    {Z X : Scheme.{0}} (j : Z ⟶ X) [IsIso j] (f : X ⟶ Spec (CommRingCat.of R))
    (M : X.Modules)
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (W : Z.Opens) (hW : IsAffineOpen W) :
    Module.Flat R (sectionModuleOverBase (j ≫ f) ((Scheme.Modules.pullback j).obj M) W) := by
  let U := inv j ⁻¹ᵁ W
  have hU : IsAffineOpen U := hW.preimage (inv j)
  have he : j ⁻¹ᵁ U = W := by
    ext x
    change (inv j) (j x) ∈ W ↔ x ∈ W
    have hx : (inv j) (j x) = x := by
      change (j ≫ inv j) x = x
      rw [IsIso.hom_inv_id]
      rfl
    rw [hx]
  let L := (Scheme.Modules.pullback j).obj M
  let η := (pullbackPushforwardAdjunction j).unit.app M
  let ηR := (toOModulePresheafHom f η).app U
  have hr : j.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso j
  let e := LinearEquiv.ofBijective ηR
    (openImmersion_sectionUnit_bijective j M U (hr.symm ▸ le_top))
  let coordinates : sectionModuleOverBase (j ≫ f) L (j ⁻¹ᵁ U) ≃ₗ[R]
      sectionModuleOverBase f M U := (pushforwardSectionEquiv f j L U).trans e.symm
  rw [← he]
  exact (Module.Flat.equiv_iff coordinates).mpr (hflat U hU)

set_option maxHeartbeats 400000 in
private theorem affine_source_baseChange_of_fibre_H1
    {S X : Scheme.{0}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (Xf : S → Scheme.{0}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (Mf : ∀ y, (Xf y).Modules) (φ : ∀ y, Nonempty ((Scheme.Modules.pullback (af y)).obj M ≅ Mf y))
    (hfib : ∀ (y : S) (K : (Xf y).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y) (gf y) (Mf y)).HSucc K 0)) :
    Module.Finite Γ(S, ⊤) Γ((pushforward g).obj M, ⊤) ∧
      Module.Projective Γ(S, ⊤) Γ((pushforward g).obj M, ⊤) ∧
      ∀ {Y X' : Scheme.{0}} (p' : X' ⟶ Y) (a : X' ⟶ X) (b : Y ⟶ S)
        (cart : IsPullback a p' g b), IsIso (pushforwardBaseChangeMap g p' a b cart.w.symm M) := by
  let U : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
  let R := Γ(S, ⊤)
  let f₀ := g ≫ S.isoSpec.hom
  let f := Limits.pullback.snd g U.2.fromSpec
  let j := Limits.pullback.fst g U.2.fromSpec
  have hp : U.2.fromSpec = S.isoSpec.inv := IsAffineOpen.fromSpec_top (X := S)
  haveI : IsIso U.2.fromSpec := hp.symm ▸ inferInstanceAs (IsIso S.isoSpec.inv)
  haveI : IsIso j := inferInstanceAs (IsIso (Limits.pullback.fst g U.2.fromSpec))
  have hbase : U.2.fromSpec ≫ S.isoSpec.hom = 𝟙 _ := by
    rw [hp, Iso.inv_hom_id]
  have hf : j ≫ f₀ = f := by
    have hj : j ≫ g = f ≫ U.2.fromSpec := Limits.pullback.condition
    calc
      j ≫ f₀ = (j ≫ g) ≫ S.isoSpec.hom := (Category.assoc _ _ _).symm
      _ = (f ≫ U.2.fromSpec) ≫ S.isoSpec.hom := congrArg (· ≫ S.isoSpec.hom) hj
      _ = f ≫ (U.2.fromSpec ≫ S.isoSpec.hom) := Category.assoc _ _ _
      _ = f := by rw [hbase, Category.comp_id]
  haveI : IsProjective f :=
    hf ▸ HodgeLean.Foundations.Program.s2_projective_precomp_iso j f₀
  have hg : g = f₀ ≫ S.isoSpec.inv := by
    change g = (g ≫ S.isoSpec.hom) ≫ S.isoSpec.inv
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  haveI : IsProjective g :=
    hg.symm ▸ HodgeLean.Foundations.Program.s2_projective_comp_base_iso f₀ S.isoSpec.inv
  haveI : IsProper g := IsProjective.isProper
  let L := (Scheme.Modules.pullback j).obj M
  haveI : L.IsQuasicoherent :=
    HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs.pullback_isQuasicoherent j M
  haveI : L.IsFiniteType := SheafOfModules.IsFiniteType.of_iso
    ((restrictFunctorIsoPullback j).app M) (isFiniteType_restrictFunctor j M inferInstance)
  have hFlat : ∀ W : (Limits.pullback g U.2.fromSpec).Opens, IsAffineOpen W →
      Module.Flat R (sectionModuleOverBase f L W) :=
    hf ▸ flat_sections_of_iso_pullback j f₀ M hflat
  obtain ⟨K₀, -⟩ := Scheme.Modules.projective_flat_finite_model_on_pullback_cover f L hFlat
  have hFibre : ∃ K : ∀ (m : Ideal R) [m.IsMaximal],
      (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R m.ResidueField)).OrderedAffineCover,
      ∀ (m : Ideal R) [m.IsMaximal],
        Subsingleton ((toOModulePresheaf
          (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R m.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap R m.ResidueField))).obj L)).HSucc (K m) 0) := by
    refine ⟨fun m _ => K₀.affinePullback (Limits.pullback.fst f
      (Scheme.TwoAffineOpenCover.specMap R m.ResidueField)), ?_⟩
    intro m hm
    let p : PrimeSpectrum R := ⟨m, inferInstance⟩
    let x := S.isoSpec.inv p
    have hx : S.isoSpec.hom x = p := by
      change (S.isoSpec.inv ≫ S.isoSpec.hom) p = p
      rw [Iso.inv_hom_id]
      rfl
    obtain ⟨_, e, he, -⟩ :=
      HodgeLean.Foundations.Library.Hilbert.residueFibre_specResidueField_iso g x p hx
    let d := Scheme.TwoAffineOpenCover.specMap R m.ResidueField
    have hpb : IsPullback (Limits.pullback.fst f d ≫ j) (Limits.pullback.snd f d) f₀ d :=
      (IsPullback.of_hasPullback f d).of_iso (Iso.refl _) (asIso j)
        (Iso.refl _) (Iso.refl _)
        (by simp only [Iso.refl_hom, Category.id_comp]; rfl)
        (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
        (by
          change f ≫ 𝟙 _ = j ≫ f₀
          exact (Category.comp_id f).trans hf.symm)
        (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    let E := (sq x).isoPullback ≪≫ e ≪≫ hpb.isoPullback.symm
    have hE : E.hom ≫ (Limits.pullback.fst f d ≫ j) = af x := by
      have he' : hpb.isoPullback.inv ≫ (Limits.pullback.fst f d ≫ j) =
          Limits.pullback.fst f₀ d := by
        calc
          _ = hpb.isoPullback.inv ≫ (hpb.isoPullback.hom ≫ Limits.pullback.fst f₀ d) :=
            congrArg (hpb.isoPullback.inv ≫ ·) hpb.isoPullback_hom_fst.symm
          _ = _ := Iso.inv_hom_id_assoc _ _
      change ((sq x).isoPullback.hom ≫ e.hom ≫ hpb.isoPullback.inv) ≫ _ = _
      rw [Category.assoc, Category.assoc, he', he, IsPullback.isoPullback_hom_fst]
    obtain ⟨φx⟩ := φ x
    let eM := (pullbackComp E.hom (Limits.pullback.fst f d)).app L ≪≫
      (pullbackComp (E.hom ≫ Limits.pullback.fst f d) j).app M ≪≫
      (pullbackCongr ((Category.assoc _ _ _).trans hE)).app M ≪≫ φx
    exact cech_HSucc_subsingleton_of_pullback_iso _ (gf x) E _ _ eM _ 0 (hfib x _)
  obtain ⟨K, hK⟩ := hFibre
  obtain ⟨hfin, hproj, -⟩ := Scheme.Modules.projective_flat_maximal_H1_baseChange f L hFlat K hK
  letI := hfin
  letI := hproj
  have hpre : g ⁻¹ᵁ (⊤ : S.Opens) = ⊤ := Scheme.Hom.preimage_top g
  have hjpre : j ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := Scheme.Hom.preimage_top j
  let N := (pushforward g).obj M
  let eNative : Γ(N, ⊤) ≃ₗ[R] sectionModuleOverBase S.isoSpec.hom N ⊤ := {
    toFun := fun x => x
    invFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      have hk : S.isoSpec.hom.constToPresheaf.app (op ⊤) = 𝟙 Γ(S, ⊤) := by
        change (Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ S.toSpecΓ.appLE ⊤ ⊤ le_top = 𝟙 _
        rw [show S.toSpecΓ.appLE ⊤ ⊤ le_top = S.toSpecΓ.appTop from
          Scheme.Hom.appLE_eq_app _, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
      change r • (show Γ(N, ⊤) from x) =
        (S.isoSpec.hom.constToPresheaf.app (op ⊤)).hom r • (show Γ(N, ⊤) from x)
      rw [hk]
      rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let ePush := Scheme.Modules.pushforwardSectionsEquiv g S.isoSpec.hom M ⊤
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M
  have hr : j.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso j
  let eUnit := LinearEquiv.ofBijective ((toOModulePresheafHom f₀ η).app ⊤)
    (openImmersion_sectionUnit_bijective j M ⊤ (hr.symm ▸ le_top))
  let ePull : sectionModuleOverBase f₀ M ⊤ ≃ₗ[R]
      sectionModuleOverBase (j ≫ f₀) L (j ⁻¹ᵁ (⊤ : X.Opens)) :=
    eUnit.trans (pushforwardSectionEquiv f₀ j L ⊤).symm
  have eTop : sectionModuleOverBase f₀ M (g ⁻¹ᵁ (⊤ : S.Opens)) ≃ₗ[R]
      sectionModuleOverBase f L ⊤ := by
    rw [hpre, ← hf, ← hjpre]
    exact ePull
  let e := eNative.trans (ePush.trans eTop)
  refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, ?_⟩
  intro Y X' p' a b cart
  let β := pushforwardBaseChangeMap g p' a b cart.w.symm M
  haveI : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map β) := by
    have hBasis : Opens.IsBasis (Set.range (Subtype.val : Y.affineOpens → Y.Opens)) := by
      rw [Subtype.range_coe_subtype]
      exact Y.isBasis_affineOpens
    apply TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    intro V
    have h : V.1 ≤ b ⁻¹ᵁ U.1 := by
      change V.1 ≤ b ⁻¹ᵁ (⊤ : S.Opens)
      rw [Scheme.Hom.preimage_top]
      exact le_top
    letI : Algebra Γ(S, U.1) Γ(Y, V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    obtain ⟨t, ht, htbij⟩ :=
      projectiveChartTensor_bijective g p' a b cart.w.symm cart.flip M U V h hFlat ⟨K, hK⟩
    obtain ⟨e, -, he⟩ := pushforwardBaseChangeMap_affineChartTensor g p' a b cart.w.symm M
      (pushforward_isQuasicoherent_of_qcqs g M) U V h
    let k := (β.val.app (op V.1)).hom.comp e.toLinearMap
    have hk : k = t := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact k.map_zero.trans t.map_zero.symm
      | tmul r s => exact (he r s).trans (ht r s).symm
      | add x z hx hz =>
        exact (k.map_add x z).trans ((congrArg₂ (· + ·) hx hz).trans (t.map_add x z).symm)
    have hb : Function.Bijective k := hk.symm ▸ htbij
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (β.val.app (op V.1)).hom
    exact (e.bijective.of_comp_iff _).mp hb
  haveI : IsIso ((Scheme.Modules.toPresheaf Y).map β) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Y.ringCatSheaf).map β)))
  exact isIso_of_reflects_iso β (Scheme.Modules.toPresheaf Y)

private theorem epi_pushforward_of_cech_H1 {X Y : Scheme.{0}} [IsAffine Y]
    (p : X ⟶ Y) [IsProper p] {M F : X.Modules} (q : M ⟶ F)
    [M.IsQuasicoherent] [F.IsQuasicoherent] [Epi q]
    (K : X.OrderedAffineCover)
    (h : Subsingleton ((Scheme.Modules.toOModulePresheaf
      (p ≫ Y.isoSpec.hom) (kernel q)).HSucc K 0)) :
    Epi ((Scheme.Modules.pushforward p).map q) := by
  let f := p ≫ Y.isoSpec.hom
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
  letI : IsProper f := inferInstanceAs (IsProper (p ≫ Y.isoSpec.hom))
  letI := h
  have hsurj : Function.Surjective (q.app ⊤) :=
    HodgeLean.Foundations.Program.G32Native.paired_global_sections_surjective_of_cech_h1 f K S hS
  let Q := (Scheme.Modules.pushforward f).map q
  let R : CommRingCat.{0} := Γ(Y, ⊤)
  let G := moduleSpecΓFunctor (R := R)
  have hΓ : Epi (G.map Q) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    have ht : f ⁻¹ᵁ (⊤ : (Spec R).Opens) = ⊤ := Scheme.Hom.preimage_top f
    change Function.Surjective (q.app (f ⁻¹ᵁ (⊤ : (Spec R).Opens)))
    rw [ht]
    exact hsurj
  letI := hΓ
  letI : ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
    Scheme.Modules.pushforward_isQuasicoherent_of_qcqs f F
  have hcounit := (tilde.adjunction (R := R)).counit.naturality Q
  have hQ : Epi Q := by
    have hmap : Epi ((tilde.functor R).map (G.map Q)) := Functor.map_epi _ _
    letI : IsIso ((Scheme.Modules.pushforward f).obj F).fromTildeΓ := inferInstance
    have htarget : Epi ((Scheme.Modules.pushforward f).obj F).fromTildeΓ :=
      IsIso.epi_of_iso ((Scheme.Modules.pushforward f).obj F).fromTildeΓ
    change (tilde.functor R).map (G.map Q) ≫ ((pushforward f).obj F).fromTildeΓ =
      ((pushforward f).obj M).fromTildeΓ ≫ Q at hcounit
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (epi_comp' hmap htarget) hcounit.symm
  let e := Scheme.Modules.pushforwardComp p Y.isoSpec.hom
  have he := e.inv.naturality q
  change Q ≫ e.inv.app F = e.inv.app M ≫
    (pushforward Y.isoSpec.hom).map ((pushforward p).map q) at he
  letI := hQ
  have hmap : Epi ((Scheme.Modules.pushforward Y.isoSpec.hom).map
      ((Scheme.Modules.pushforward p).map q)) := epi_of_epi_fac he.symm
  letI : (Scheme.Modules.pushforward Y.isoSpec.hom).Faithful := inferInstance
  exact (Scheme.Modules.pushforward Y.isoSpec.hom).epi_of_epi_map hmap

set_option maxHeartbeats 400000 in
private theorem finiteLocallyFree_of_projective_sections {Y : Scheme.{0}} [IsAffine Y]
    (N : Y.Modules) [N.IsQuasicoherent]
    [Module.Finite Γ(Y, ⊤) Γ(N, ⊤)] [Module.Projective Γ(Y, ⊤) Γ(N, ⊤)] :
    ConstantRank.FiniteLocallyFree N := by
  intro y
  let R := Γ(Y, ⊤)
  let M := Γ(N, ⊤)
  let x : PrimeSpectrum R := Y.isoSpec.hom y
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  letI : Module.Free (Localization.AtPrime x.asIdeal)
      (LocalizedModule x.asIdeal.primeCompl M) := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers x.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M) (Localization.AtPrime x.asIdeal)
  let U := Y.basicOpen r
  have hy : y ∈ U := by
    rw [show U = Y.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen r from
      (Y.map_PrimeSpectrum_basicOpen_of_affine r).symm]
    exact hr
  let hU : IsAffineOpen U := (isAffineOpen_top Y).basicOpen r
  let A := Γ(Y, U)
  let M' := Γ(N, U)
  letI : Nontrivial A := (Y.presheaf.germ U y hy).hom.domain_nontrivial
  let l := Y.basicOpen_le r
  letI : Algebra R A := (Y.presheaf.map (homOfLE l).op).hom.toAlgebra
  letI : Module R M' := Module.compHom M' (algebraMap R A)
  letI : IsScalarTower R A M' := IsScalarTower.of_compHom _ _ _
  letI : IsLocalization.Away r A := (isAffineOpen_top Y).isLocalization_basicOpen r
  letI : IsLocalizedModule (Submonoid.powers r) (N.resₗ l) :=
    N.isLocalizedModule_resₗ_basicOpen (isAffineOpen_top Y) r
  let e := IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) A
  letI : Module (Localization.Away r) M' := Module.compHom M' e.toRingEquiv.toRingHom
  have hcompose : e.toRingEquiv.toRingHom.comp (algebraMap R (Localization.Away r)) = algebraMap R A :=
    RingHom.ext e.commutes
  letI : IsScalarTower R (Localization.Away r) M' :=
    IsScalarTower.of_algebraMap_smul fun a m =>
      congrArg (fun c : A => c • m) (DFunLike.congr_fun hcompose a)
  let E := (IsLocalizedModule.iso (Submonoid.powers r) (N.resₗ l)).extendScalarsOfIsLocalization
    (Submonoid.powers r) (Localization.Away r)
  letI := hfree
  let b := Module.Free.chooseBasis (Localization.Away r) (LocalizedModule.Away r M)
  let b' := (b.map E).mapCoeffs e.toRingEquiv (fun _ _ => rfl)
  letI : Module.Finite A M' := Module.Finite.of_isLocalizedModule (Submonoid.powers r) (N.resₗ l)
  letI : Finite (Module.Free.ChooseBasisIndex (Localization.Away r) (LocalizedModule.Away r M)) :=
    Module.Finite.finite_basis b'
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex (Localization.Away r) (LocalizedModule.Away r M))
  let j : Spec A ⟶ Y := hU.fromSpec
  let V := U.toScheme
  let i : Spec A ⟶ V := hU.isoSpec.inv
  letI : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let N₀ := N.restrict j
  let ι := Module.Free.ChooseBasisIndex (Localization.Away r) (LocalizedModule.Away r M)
  let n := Fintype.card ι
  let B := ((b'.reindex (Fintype.equivFin ι)).map (N.topSectionsEquiv hU)).repr
  let e₀ : N₀ ≅ f5sheaf_free (Spec A) (Fin n) :=
    (asIso N₀.fromTildeΓ).symm ≪≫
      (tilde.functor A).mapIso B.toModuleIso ≪≫ tildeFinsupp (Fin n)
  refine ⟨U, n, hy, ⟨?_⟩⟩
  have hj : i ≫ U.ι = j := rfl
  let P := Scheme.Modules.pullback i
  let Q := Scheme.Modules.pullback hU.isoSpec.hom
  let eSource : P.obj (N.restrict U.ι) ≅ N₀ :=
    ((Scheme.Modules.restrictFunctorIsoPullback i).app (N.restrict U.ι)).symm ≪≫
      ((Scheme.Modules.restrictFunctorComp i U.ι).app N).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hj).app N
  let eId : Q.obj (P.obj (N.restrict U.ι)) ≅ N.restrict U.ι :=
    (pullbackComp hU.isoSpec.hom i).app _ ≪≫
      (pullbackCongr hU.isoSpec.hom_inv_id).app _ ≪≫ (Scheme.Modules.pullbackId V).app _
  exact eId.symm ≪≫ Q.mapIso (eSource ≪≫ e₀) ≪≫ f5sheaf_pullbackFreeIso _ _

set_option maxHeartbeats 400000 in
/-- In high degree the section restriction gives a locally free quotient
of rank `P(d)`, with its canonical comparison after any test-base change.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §3 Theorem 3.7 and §5 diagram (**); Hartshorne, Algebraic Geometry (1977), Ch. III Theorem 12.11. -/
theorem flatProjectiveTwist_baseChange_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        let M := (Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
          (projectiveDegreeTwist n d)
        let F := (Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj M)
        let Q := (Scheme.Modules.pushforward p).map q
        Epi Q ∧
          f5_IsLocallyFreeOfRank ⌊P.eval (d : ℚ)⌋₊ ((Scheme.Modules.pushforward p).obj F) ∧
          ∀ (T' : Over (Spec ↧ℂ)) (b : T' ⟶ T),
            let a := productMap (degreeProjectiveSpace n) b
            let p' := pullback.snd (degreeProjectiveSpace n).hom T'.hom
            let w : p' ≫ b.left = a ≫ p := (productMap_isPullback (degreeProjectiveSpace n) b).w.symm
            IsIso (pushforwardBaseChangeMap p p' a b.left w F) ∧
              f5sheaf_QuotIso ((Scheme.Modules.pullback b.left).map Q)
                (pushforwardBaseChangeMap p p' a b.left w M ≫
                  (Scheme.Modules.pushforward p').map ((Scheme.Modules.pullback a).map q)) := by
  obtain ⟨D, hD⟩ := uniformHilbertDegree_residueFibre n P (uniformFieldDegreeSections n P)
  refine ⟨D, ?_⟩
  intro T _ _ J hJ d hd p q M F Q
  have hflat : Flat (J.subschemeι ≫ p) := hJ.1
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n T
  letI := hR
  letI := hproj
  haveI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  haveI : IsProjective p := projective_pullback_snd _ _
  haveI : IsProper p := IsProjective.isProper
  obtain ⟨⟨hMq, -, -⟩, ⟨hFq, hFf, hFflat⟩⟩ :=
    hilbertTwistRestriction_flatSections n d T J hflat
  letI : M.IsQuasicoherent := hMq
  letI : F.IsQuasicoherent := hFq
  letI : F.IsFiniteType := hFf
  letI : Epi q := HilbertCohomologyInputsChecks.twistRestriction_epi (d := d) J
  let fy : ∀ y : T.left, Over.mk (T.left.fromSpecResidueField y ≫ T.hom) ⟶ T :=
    fun y => Over.homMk (T.left.fromSpecResidueField y) rfl
  let Xf : T.left → Scheme.{0} := fun y =>
    pullback (degreeProjectiveSpace n).hom (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom
  let gf : ∀ y, Xf y ⟶ Spec (T.left.residueField y) := fun y =>
    pullback.snd (degreeProjectiveSpace n).hom (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom
  let af : ∀ y, Xf y ⟶ pullback (degreeProjectiveSpace n).hom T.hom := fun y =>
    productMap (degreeProjectiveSpace n) (fy y)
  have sq : ∀ y, IsPullback (af y) (gf y) p (T.left.fromSpecResidueField y) :=
    fun y => productMap_isPullback (degreeProjectiveSpace n) (fy y)
  obtain ⟨hFin, hProj, hChange⟩ :=
    affine_source_baseChange_of_fibre_H1 (S := T.left) p F hFflat Xf gf af sq _
      (fun y => by
        obtain ⟨-, e, -⟩ := hilbertTwistRestriction_residue_iso n d T J hflat y
        exact ⟨e⟩)
      (fun y K => ((hD T J hJ d hd y).2.1 K 0).2)
  letI := hFin
  letI := hProj
  letI : ((pushforward p).obj F).IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs p F
  obtain ⟨K, -⟩ := Scheme.Modules.projective_flat_finite_model_on_pullback_cover
    (p ≫ T.left.isoSpec.hom) F hFflat
  have hH1 := hilbertTwistCech_vanishing_from_fibres n d T J hflat
    (fun y => (hD T J hJ d hd y).2.1) K 0
  refine ⟨epi_pushforward_of_cech_H1 p (M := M) (F := F) q K hH1.1, ?_, ?_⟩
  · apply locallyFreeOfRank_of_residue_finrank _ _ (finiteLocallyFree_of_projective_sections _)
    exact hilbertTwistRestriction_residue_finrank_from_fibres n d _ T J hflat
      (fun y => ⟨fun K i => ((hD T J hJ d hd y).2.1 K i).2, (hD T J hJ d hd y).2.2⟩)
  · intro T' b a p' w
    have hβ : IsIso (pushforwardBaseChangeMap p p' a b.left w F) :=
      hChange p' a b.left (productMap_isPullback (degreeProjectiveSpace n) b)
    exact ⟨hβ, pushforwardQuotient_baseChange p p' a b.left w q hβ⟩

/-- In high degree the relative kernel generates its twist, and evaluating the
kernel of the section restriction recovers the original ideal sheaf.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5 diagram (**) and Use of m-Regularity; Mumford, Lectures on Curves on an Algebraic Surface (1966), Ch. 15. -/
theorem flatProjectiveTwist_kernelGenerated_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
          hilbertIdealOfSectionQuotient p ((Scheme.Modules.pushforward p).map q) = J := by
  obtain ⟨D, hD⟩ := uniformHilbertDegree_residueFibre n P (uniformFieldDegreeSections n P)
  refine ⟨D, ?_⟩
  intro T _ _ J hJ d hd p q
  have hflat : Flat (J.subschemeι ≫ p) := hJ.1
  have hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) :=
    hilbertTwistKernel_counit_epi_from_fibres n d T J hflat
      (fun y => ⟨(hD T J hJ d hd y).1, fun K i => ((hD T J hJ d hd y).2.1 K i).1⟩)
  exact ⟨hgen, hilbertIdealOfSectionQuotient_recover p J _
    (GrassmannianDegreeQuotientProofs.productDegreeTwist_line n d T)
    (GrassmannianDegreeQuotientProofs.pulledDegreeRestrictionKernel_quasicoherent J) hgen⟩

#print axioms flatProjectiveTwist_baseChange_aux
#print axioms flatProjectiveTwist_kernelGenerated_aux

end HodgeLean.Foundations.Library.Hilbert
