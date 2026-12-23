module

public import HodgeLean.Foundations.Library.Hilbert.FlatProjectiveTwistProofs
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsChecks
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
public import HodgeLean.Foundations.Library.BaseChange.FlatHighTwistBaseChange
public import HodgeLean.Foundations.Curves.Picard.LineBundles.DivisorPullbackSquares
import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartTensor
import HodgeLean.Foundations.Library.BaseChange.OpenSectionUnit
import HodgeLean.Foundations.Library.BaseChange.PushforwardSections
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeSchemeRestriction
import HodgeLean.Ported.Hironaka.Scheme.Modules.Sections
import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishing
import HodgeLean.Foundations.Library.Hilbert.ProjectivePresentsBaseChange
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFiniteCoefficients
import HodgeLean.Foundations.Library.BaseChange.PushforwardCochains
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit

/-! # Proof targets: flat strata base change in high twist (H-hilb unit U1c, statement 2)

For a flat closed subscheme `Z` of `ℙⁿ_S` over an affine Noetherian base `S`, the sections of
`𝒪_Z(d)` commute with every base change `T → S` from one twist on. Route: Serre vanishing on
`ℙⁿ_S` for `𝒪_Z(d)` (`projectiveFlattening_twistRestriction_serreVanishing_aux`: Serre vanishing
on the closed subscheme `Z ⊆ Proj Γ(S)[x₀..xₙ]`, `finite_twist_HSucc_subsingleton`, moved along the
presenting isomorphism `Proj Γ(S)[x₀..xₙ] ≅ ℙⁿ_S`, the coefficient extension of `𝒪(d)` and the
affine pushforward comparison of Čech complexes), then statement 1's fibre half
(`projective_flat_fibre_HSucc_zero_of_total`) moved to the residue fibres by
`residueFibre_specResidueField_iso`, then the affine chart comparison
(`affine_source_baseChange_of_fibre_H1`, a public copy of the private helper of
`FlatProjectiveTwistProofs`), then naturality of the comparison in the module to pass from
`i^* pr₁^* 𝒪(d)` to `(pr₁ ∘ i)^* 𝒪(d)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)
open Opposite TopologicalSpace
open scoped TensorProduct
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFlatStratumProofs

open Scheme.Modules (pushforward pullbackComp pullbackCongr restrictFunctorIsoPullback
  pullbackPushforwardAdjunction
  toOModulePresheaf toOModulePresheafHom sectionModuleOverBase isFiniteType_restrictFunctor
  cech_HSucc_subsingleton_of_pullback_iso pushforward_isQuasicoherent_of_qcqs)
open HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

theorem flat_sections_of_iso_pullback {R : Type} [CommRing R]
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
theorem affine_source_baseChange_of_fibre_H1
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

/-- The degree-zero comparison is natural in the module. -/
theorem pushforwardBaseChangeMap_naturality {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) {M N : X.Modules} (φ : M ⟶ N) :
    (Scheme.Modules.pullback b).map ((pushforward p).map φ) ≫
        pushforwardBaseChangeMap p p' a b w N =
      pushforwardBaseChangeMap p p' a b w M ≫
        (pushforward p').map ((Scheme.Modules.pullback a).map φ) := by
  let e := pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm
  change (Scheme.Modules.pullback b).map ((pushforward p).map φ) ≫
      ((pullbackPushforwardAdjunction p').homEquiv _ _)
        (e.hom.app ((pushforward p).obj N) ≫
          (Scheme.Modules.pullback a).map ((pullbackPushforwardAdjunction p).counit.app N)) =
    ((pullbackPushforwardAdjunction p').homEquiv _ _)
        (e.hom.app ((pushforward p).obj M) ≫
          (Scheme.Modules.pullback a).map ((pullbackPushforwardAdjunction p).counit.app M)) ≫
      (pushforward p').map ((Scheme.Modules.pullback a).map φ)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  have h1 := e.hom.naturality ((pushforward p).map φ)
  have h2 := (pullbackPushforwardAdjunction p).counit.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at h1 h2
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    h2]

/-- Serre step: Serre vanishing for `𝒪_Z(d)` on `ℙⁿ_S` over an affine Noetherian base, with
no flatness hypothesis on `Z`. -/
theorem projectiveFlattening_twistRestriction_serreVanishing_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ L : (pullback (degreeProjectiveSpace n).hom S.hom).OrderedAffineCover, ∀ q : ℕ,
        Subsingleton ((toOModulePresheaf
          (pullback.snd (degreeProjectiveSpace n).hom S.hom ≫ S.left.isoSpec.hom)
          ((pushforward J.subschemeι).obj
            ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom
              S.hom)).obj (projectiveDegreeTwist n d)))).HSucc L q) := by
  letI : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  letI : IsNoetherianRing Γ(S.left, ⊤) := (hilbertFamily_projective_noetherian n S).1
  obtain ⟨e, hfst, hsnd⟩ := ProjectivePresentsBaseChange.exists_presentingIso n (S := S)
  let j := J.subschemeι ≫ e.inv
  haveI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (J.subschemeι ≫ e.inv))
  haveI := Scheme.Modules.isQuasicoherent_unit_module J.subscheme
  haveI := Scheme.Modules.isFiniteType_unit_module J.subscheme
  obtain ⟨c, hc⟩ := finite_twist_HSucc_subsingleton j
    (MonoidalCategoryStruct.tensorUnit J.subscheme.Modules)
  refine ⟨c, fun d hd => ⟨ProjSpace.stdCoverPullback e.inv, fun q => ?_⟩⟩
  have hj : j ≫ ProjSpace.map ℂ Γ(S.left, ⊤) n =
      J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom := by
    change (J.subschemeι ≫ e.inv) ≫ ProjSpace.map ℂ Γ(S.left, ⊤) n = _
    rw [← hfst, Category.assoc, Iso.inv_hom_id_assoc]
  have hinv : e.inv ≫ ProjSpace.π Γ(S.left, ⊤) n =
      pullback.snd (degreeProjectiveSpace n).hom S.hom ≫ S.left.isoSpec.hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsnd, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hbase : j ≫ ProjSpace.π Γ(S.left, ⊤) n =
      J.subschemeι ≫ (pullback.snd (degreeProjectiveSpace n).hom S.hom ≫ S.left.isoSpec.hom) := by
    change (J.subschemeι ≫ e.inv) ≫ ProjSpace.π Γ(S.left, ⊤) n = _
    rw [Category.assoc, hinv]
  obtain ⟨τ⟩ := projectiveTwist_coefficientExtension_commRing ℂ Γ(S.left, ⊤) n d
  let ψ : MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorUnit J.subscheme.Modules)
        ((Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)) ≅
      (Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom
        S.hom)).obj (projectiveDegreeTwist n d) :=
    MonoidalCategoryStruct.leftUnitor _ ≪≫ (Scheme.Modules.pullback j).mapIso τ.symm ≪≫
      (pullbackComp j (ProjSpace.map ℂ Γ(S.left, ⊤) n)).app _ ≪≫ (pullbackCongr hj).app _
  have h1 : Subsingleton ((toOModulePresheaf (j ≫ ProjSpace.π Γ(S.left, ⊤) n)
      ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom
        S.hom)).obj (projectiveDegreeTwist n d))).HSucc (ProjSpace.stdCoverPullback j) q) :=
    Scheme.Modules.CechSchemeIsoTransport.hSucc_subsingleton_of_iso _ ψ.symm _ q (hc d hd q)
  rw [hbase] at h1
  exact @Equiv.subsingleton _ _ (Scheme.Modules.pushforwardHSuccEquiv J.subschemeι
    (pullback.snd (degreeProjectiveSpace n).hom S.hom ≫ S.left.isoSpec.hom)
    ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom
      S.hom)).obj (projectiveDegreeTwist n d))
    (ProjSpace.stdCoverPullback e.inv) q).toEquiv h1

/-- Statement 2 of U1c: on a flat stratum the ambient comparison of `E_d` is invertible after
every base change, from one twist on. -/
theorem projectiveFlattening_flatStratum_baseChangeEventually_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hJ : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (T : Over (Spec ↧ℂ)) (g : T ⟶ S),
      let X := degreeProjectiveSpace n
      let a := productMap X g
      let p := pullback.snd X.hom S.hom
      let q := pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (Scheme.Modules.pushforwardBaseChangeMap p q a g.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm F) := by
  obtain ⟨D, hD⟩ := projectiveFlattening_twistRestriction_serreVanishing_aux n J
  refine ⟨D, fun d hd T g => ?_⟩
  intro X a p q F
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n S
  letI := hR
  letI := hproj
  obtain ⟨⟨hMq, -, -⟩, ⟨hFq, hFf, hFflat⟩⟩ :=
    hilbertTwistRestriction_flatSections n d S J hJ
  let M := (Scheme.Modules.pullback (pullback.fst X.hom S.hom)).obj (projectiveDegreeTwist n d)
  let G := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
  letI : G.IsQuasicoherent := hFq
  letI : G.IsFiniteType := hFf
  let ψ : F ≅ G := (pushforward J.subschemeι).mapIso
    ((pullbackComp J.subschemeι (pullback.fst X.hom S.hom)).app (projectiveDegreeTwist n d)).symm
  have hvan : ∃ L : (pullback X.hom S.hom).OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf (p ≫ S.left.isoSpec.hom) G).HSucc L q) := by
    obtain ⟨L, hL⟩ := hD d hd
    exact ⟨L, fun q => Scheme.Modules.CechSchemeIsoTransport.hSucc_subsingleton_of_iso
      (p ≫ S.left.isoSpec.hom) ψ.symm L q (hL q)⟩
  have hfib0 := projective_flat_fibre_HSucc_zero_of_total (p ≫ S.left.isoSpec.hom) G hFflat hvan
  obtain ⟨-, -, hChange⟩ := affine_source_baseChange_of_fibre_H1 (S := S.left) p G hFflat
    (fun y => pullback p (S.left.fromSpecResidueField y))
    (fun y => pullback.snd p (S.left.fromSpecResidueField y))
    (fun y => pullback.fst p (S.left.fromSpecResidueField y))
    (fun y => IsPullback.of_hasPullback p (S.left.fromSpecResidueField y))
    (fun y => (Scheme.Modules.pullback (pullback.fst p (S.left.fromSpecResidueField y))).obj G)
    (fun y => ⟨Iso.refl _⟩)
    (fun y K => by
      let 𝔭 : PrimeSpectrum Γ(S.left, ⊤) := S.left.isoSpec.hom y
      obtain ⟨-, e, he, -⟩ := HodgeLean.Foundations.Library.Hilbert.residueFibre_specResidueField_iso
        p y 𝔭 rfl
      have hfst : e.symm.hom ≫ pullback.fst p (S.left.fromSpecResidueField y) =
          pullback.fst (p ≫ S.left.isoSpec.hom) (Scheme.TwoAffineOpenCover.specMap Γ(S.left, ⊤)
            𝔭.asIdeal.ResidueField) := by
        rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]
      exact cech_HSucc_subsingleton_of_pullback_iso
        (pullback.snd p (S.left.fromSpecResidueField y))
        (pullback.snd (p ≫ S.left.isoSpec.hom) (Scheme.TwoAffineOpenCover.specMap Γ(S.left, ⊤)
          𝔭.asIdeal.ResidueField)) e.symm
        ((Scheme.Modules.pullback (pullback.fst p (S.left.fromSpecResidueField y))).obj G)
        ((Scheme.Modules.pullback (pullback.fst (p ≫ S.left.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(S.left, ⊤)
            𝔭.asIdeal.ResidueField))).obj G)
        ((pullbackComp e.symm.hom (pullback.fst p (S.left.fromSpecResidueField y))).app G ≪≫
          (pullbackCongr hfst).app G)
        K 0 (hfib0 _ _ 0))
  have cart := HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g
  haveI hG : IsIso (pushforwardBaseChangeMap p q a g.left cart.w.symm G) := hChange q a g.left cart
  have hnat := pushforwardBaseChangeMap_naturality p q a g.left cart.w.symm ψ.hom
  haveI : IsIso (pushforwardBaseChangeMap p q a g.left cart.w.symm F ≫
      (pushforward q).map ((Scheme.Modules.pullback a).map ψ.hom)) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((pushforward q).map ((Scheme.Modules.pullback a).map ψ.hom))

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFlatStratumProofs
