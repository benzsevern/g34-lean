module

public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreNakayama
public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensor
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs

import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartTensor
import HodgeLean.Foundations.Library.BaseChange.OpenSectionUnit
import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeSchemeRestriction

/-! # Statement: relative generation from residue fibres

Three statements for `ResidueFibreGeneration`.

* `pushforwardBaseChangeMap_residue_isIso_of_fibre_H1_aux`, degree-zero base change at a
  residue point as an isomorphism of sheaves on `Spec κ(y)`. The top open is a basis
  because the field spectrum has one point. On the pair of top affine charts, transport
  flatness across the source chart isomorphism and Čech vanishing across the corresponding
  fibre isomorphisms. Then `projectiveChartTensor_bijective` gives the geometric comparison
  and its pure-tensor law. The same law for the original comparison comes from
  `pushforwardBaseChangeMap_affineChartTensor` and quasicoherence of the pushforward from
  unit 5. Tensor induction identifies the maps, and the basis test gives the sheaf isomorphism.
* `pullback_counit_epi_of_baseChange_epi_aux`, the counit square. Route: by the definition of
  `pushforwardBaseChangeMap` as an adjoint transpose, `p'^* β ≫ ε'_{a^* M} = e.hom ≫ a^* ε_M`
  with `e : p'^* b^* ≅ a^* p^*` built from `pullbackComp` and `pullbackCongr w`
  (`Adjunction.homEquiv_counit`). `p'^*` is a left adjoint, so it preserves the epimorphism
  `β`; the left side is a composite of epimorphisms, and `e.hom` is an isomorphism, so
  `a^* ε_M` is an epimorphism (`epi_of_epi`).
* `epi_of_residueFibre_pullback_epi_aux`, fibrewise Nakayama, through affine charts (the
  quasicoherence of `M` and `N` is what makes this route available). Let `C` be the cokernel of
  `φ`; it is quasicoherent (`isQuasicoherent_cokernel`) and a quotient of `N`, so of finite type.
  `pullback (af y)` is a left adjoint, so it preserves cokernels, and `(af y)^* C = 0` for every
  `y`. Every morphism `t : Spec K ⟶ X` from the spectrum of a field lifts through the fibre over
  the image point (`sq y` and `descResidueField_stalkClosedPointTo_fromSpecResidueField`), so
  `t^* C = 0`. On the chart `Spec A ⟶ X` of an affine open, with `Q` the finite `A`-module of
  sections of the restriction, `t = Spec κ(p) ⟶ Spec A ⟶ X` gives `κ(p) ⊗_A Q = 0` through the
  affine pullback of associated sheaves, for every prime `p`; Nakayama gives `Q = 0`. These
  charts cover `X`, so `C = 0` and `φ` is an epimorphism. The helpers are in
  `ResidueFibreNakayama`.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules
universe u

open HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs
open Opposite TopologicalSpace

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

private theorem isIso_of_global_sections_on_subsingleton {Z : Scheme.{0}} [Subsingleton Z]
    {P Q : Z.Modules} (m : P ⟶ Q)
    (h : Function.Bijective (m.val.app (op ⊤)).hom) : IsIso m := by
  let B : Unit → Z.Opens := fun _ => ⊤
  have hB : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    exact ⟨⊤, ⟨(), rfl⟩, Opens.mem_top x, fun z _ => (Subsingleton.elim x z) ▸ hx⟩
  haveI : IsIso ((SheafOfModules.toSheaf Z.ringCatSheaf).map m) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := B) hB
    intro _
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h
  haveI : IsIso ((Scheme.Modules.toPresheaf Z).map m) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Z.ringCatSheaf).map m)))
  exact isIso_of_reflects_iso m (Scheme.Modules.toPresheaf _)

private theorem flat_sections_of_iso_pullback {R : Type} [CommRing R]
    {Z X : Scheme.{0}} (j : Z ⟶ X) [IsIso j] (f : X ⟶ Spec (CommRingCat.of R))
    (M : X.Modules)
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (W : Z.Opens) (hW : IsAffineOpen W) :
    Module.Flat R (sectionModuleOverBase (j ≫ f) ((pullback j).obj M) W) := by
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
  let L := (pullback j).obj M
  let η := (pullbackPushforwardAdjunction j).unit.app M
  let ηR := (toOModulePresheafHom f η).app U
  have hr : j.opensRange = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨inv j x, ?_⟩
    change (inv j ≫ j) x = x
    rw [IsIso.inv_hom_id]
    rfl
  let e := LinearEquiv.ofBijective ηR
    (openImmersion_sectionUnit_bijective j M U (hr.symm ▸ le_top))
  let coordinates : sectionModuleOverBase (j ≫ f) L (j ⁻¹ᵁ U) ≃ₗ[R]
      sectionModuleOverBase f M U := (pushforwardSectionEquiv f j L U).trans e.symm
  rw [← he]
  exact (Module.Flat.equiv_iff coordinates).mpr (hflat U hU)

set_option maxHeartbeats 400000 in
/-- Degree-zero base change at every residue point is an isomorphism for a projective flat
family whose fibres have no first Čech cohomology. -/
theorem pushforwardBaseChangeMap_residue_isIso_of_fibre_H1_aux
    {S X : Scheme.{0}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (Xf : S → Scheme.{0}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (Mf : ∀ y, (Xf y).Modules) (φ : ∀ y, Nonempty ((pullback (af y)).obj M ≅ Mf y))
    (hfib : ∀ (y : S) (K : (Xf y).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y) (gf y) (Mf y)).HSucc K 0))
    (y : S) :
    IsIso (pushforwardBaseChangeMap g (gf y) (af y) (S.fromSpecResidueField y) (sq y).w.symm M) := by
  let U : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
  let V : (Spec (S.residueField y)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let b := S.fromSpecResidueField y
  let h : V.1 ≤ b ⁻¹ᵁ U.1 := le_rfl
  let w := (sq y).w.symm
  letI : Algebra Γ(S, U.1) Γ(Spec (S.residueField y), V.1) :=
    (b.appLE U.1 V.1 h).hom.toAlgebra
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
  let L := (pullback j).obj M
  haveI : L.IsQuasicoherent :=
    HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs.pullback_isQuasicoherent j M
  haveI : L.IsFiniteType := SheafOfModules.IsFiniteType.of_iso
    ((restrictFunctorIsoPullback j).app M) (isFiniteType_restrictFunctor j M inferInstance)
  have hFlat : ∀ W : (Limits.pullback g U.2.fromSpec).Opens, IsAffineOpen W →
      Module.Flat R (sectionModuleOverBase f L W) :=
    hf ▸ flat_sections_of_iso_pullback j f₀ M hflat
  obtain ⟨K₀, -⟩ := projective_flat_finite_model_on_pullback_cover f L hFlat
  have ht := projectiveChartTensor_bijective g (gf y) (af y) b w (sq y).flip M U V h hFlat
  obtain ⟨t, htensor, htbij⟩ := ht (by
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
    exact cech_HSucc_subsingleton_of_pullback_iso _ (gf x) E _ _ eM _ 0 (hfib x _))
  obtain ⟨e, -, he⟩ := pushforwardBaseChangeMap_affineChartTensor g (gf y) (af y) b w M
    (pushforward_isQuasicoherent_of_qcqs g M) U V h
  let β := pushforwardBaseChangeMap g (gf y) (af y) b w M
  let k := (β.val.app (op V.1)).hom.comp e.toLinearMap
  have hk : k = t := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact k.map_zero.trans t.map_zero.symm
    | tmul r s => exact (he r s).trans (htensor r s).symm
    | add x z hx hz =>
      exact (k.map_add x z).trans ((congrArg₂ (· + ·) hx hz).trans (t.map_add x z).symm)
  have hb : Function.Bijective k := hk.symm ▸ htbij
  haveI : Subsingleton (Spec (S.residueField y)) := inferInstance
  exact isIso_of_global_sections_on_subsingleton β ((e.bijective.of_comp_iff _).mp hb)

/-- Pulled back along the top arrow of a commuting square, the counit of `p` is an
epimorphism when the base-change map is one and the counit of `p'` at the pulled-back module
is one. -/
theorem pullback_counit_epi_of_baseChange_epi_aux {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules)
    (hβ : Epi (pushforwardBaseChangeMap p p' a b w M))
    (hε : Epi ((pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M))) :
    Epi ((pullback a).map ((pullbackPushforwardAdjunction p).counit.app M)) := by
  have key : (pullback p').map (pushforwardBaseChangeMap p p' a b w M) ≫
      (pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M) =
      (pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).hom.app
          ((pushforward p).obj M) ≫
        (pullback a).map ((pullbackPushforwardAdjunction p).counit.app M) := by
    have h1 : ((pullbackPushforwardAdjunction p').homEquiv
        ((pullback b).obj ((pushforward p).obj M)) ((pullback a).obj M)).symm
          (pushforwardBaseChangeMap p p' a b w M) =
        (pullback p').map (pushforwardBaseChangeMap p p' a b w M) ≫
          (pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M) := by
      simp only [Adjunction.homEquiv_counit]
    rw [← h1]
    exact Equiv.symm_apply_apply _ _
  have hl : Epi ((pullback p').map (pushforwardBaseChangeMap p p' a b w M) ≫
      (pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M)) := epi_comp _ _
  rw [key] at hl
  exact epi_of_epi ((pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).hom.app
    ((pushforward p).obj M)) ((pullback a).map ((pullbackPushforwardAdjunction p).counit.app M))

/-- Fibrewise Nakayama: a morphism of quasicoherent sheaves into a sheaf of finite type is an epimorphism when its
pullback to every residue fibre is one. -/
theorem epi_of_residueFibre_pullback_epi_aux {S X : Scheme.{u}} (g : X ⟶ S)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType] (φ : M ⟶ N)
    (Xf : S → Scheme.{u}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (h : ∀ y, Epi ((pullback (af y)).map φ)) : Epi φ := by
  haveI : (cokernel φ).IsQuasicoherent := isQuasicoherent_cokernel φ
  haveI : (cokernel φ).IsFiniteType :=
    @SheafOfModules.isFiniteType_of_epi _ _ _ _ X.ringCatSheaf _ _ N (cokernel φ) (cokernel.π φ)
      (inferInstance : Epi (C := X.Modules) (cokernel.π φ)) (by assumption)
  have hfib : ∀ y, IsZero ((pullback (af y)).obj (cokernel φ)) := fun y => by
    haveI := h y
    exact (isZero_cokernel_of_epi ((pullback (af y)).map φ)).of_iso
      (PreservesCokernel.iso (pullback (af y)) φ)
  exact Preadditive.epi_of_isZero_cokernel φ
    (HodgeLean.Foundations.Library.BaseChange.ResidueFibreNakayama.isZero_of_isZero_pullback_spec_field
      (cokernel φ)
      (HodgeLean.Foundations.Library.BaseChange.ResidueFibreNakayama.isZero_pullback_spec_field
        g Xf gf af sq (cokernel φ) hfib))

#print axioms pushforwardBaseChangeMap_residue_isIso_of_fibre_H1_aux
#print axioms pullback_counit_epi_of_baseChange_epi_aux
#print axioms epi_of_residueFibre_pullback_epi_aux

end AlgebraicGeometry.Scheme.Modules
