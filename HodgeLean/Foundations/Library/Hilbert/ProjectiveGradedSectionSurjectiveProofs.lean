module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMapDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistGlobalSurjective
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSections
public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjectionProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveSubschemeTransport
import HodgeLean.Ported.Hironaka.Algebra.Proj.BaseChange

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveGradedSectionSurjectiveProofs

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

set_option maxHeartbeats 400000 in
theorem closedSubscheme_unit_epi_aux {X : Scheme.{u}} (I : X.IdealSheafData) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
      (𝟙_ X.Modules)) := by
  let j := I.subschemeι
  let M : X.Modules := 𝟙_ X.Modules
  let N := (Scheme.Modules.pullback j).obj M
  let q : M ⟶ (Scheme.Modules.pushforward j).obj N :=
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M
  let σ : Γ(M, ⊤) := Scheme.Modules.unitSection ⊤
  let b : Γ(N, ⊤) := q.app ⊤ σ
  have hσ : ∀ W : X.Opens, W ≤ ⊤ →
      Function.Bijective fun g : Γ(X, W) =>
        g • (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ : Γ(M, W)) :=
    fun W _ => Scheme.Modules.isFrameOn_unitSection (U := (⊤ : X.Opens)) ⊤ le_top le_top
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective q).mpr
  intro U t x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hf := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul j M σ hσ (j ⁻¹ᵁ V)
    (j.preimage_mono le_top)
  obtain ⟨c, hc⟩ := hf.surjective
    (show Γ(N, j ⁻¹ᵁ V) from ((Scheme.Modules.pushforward j).obj N).presheaf.map
      (homOfLE hVU).op t)
  obtain ⟨r, hr⟩ := j.app_surjective V hV c
  refine ⟨V, hVU, hxV, r • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ, ?_⟩
  rw [Scheme.Modules.Hom.app_smul]
  have he : q.app V (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ) =
      N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V ≤ ⊤)).op b :=
    (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta
      j M (le_top : V ≤ ⊤) σ).symm
  rw [he]
  change (j.app V r : Γ(I.subscheme, j ⁻¹ᵁ V)) •
      N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V ≤ ⊤)).op b =
    ((Scheme.Modules.pushforward j).obj N).presheaf.map (homOfLE hVU).op t
  exact (congrArg (fun z : Γ(I.subscheme, j ⁻¹ᵁ V) =>
    z • N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V ≤ ⊤)).op b) hr).trans hc

#print axioms closedSubscheme_unit_epi_aux

theorem closedSubscheme_unit_tensor_hom_aux {X : Scheme.{u}} (I : X.IdealSheafData)
    (L : X.Modules) :
    ∃ ψ : (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj (𝟙_ X.Modules)) ⊗ L ⟶
        (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
          (𝟙_ X.Modules) ▷ L) ≫ ψ =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L :=
  PushforwardProjectionProofs.pushforwardPullbackUnit_tensor_hom_aux I.subschemeι L

#print axioms closedSubscheme_unit_tensor_hom_aux

theorem closedSubscheme_unit_tensor_isIso_aux {X : Scheme.{u}} (I : X.IdealSheafData)
    (L : X.Modules) (hL : L.IsInvertible)
    (ψ : (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj (𝟙_ X.Modules)) ⊗ L ⟶
        (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj L))
    (hψ : ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
          (𝟙_ X.Modules) ▷ L) ≫ ψ =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L) :
    IsIso ψ :=
  PushforwardProjectionProofs.closedImmersion_unit_tensor_isIso_aux I.subschemeι L hL ψ hψ

#print axioms closedSubscheme_unit_tensor_isIso_aux

theorem closedSubscheme_unit_tensor_aux {X : Scheme.{u}} (I : X.IdealSheafData)
    (L : X.Modules) (hL : L.IsInvertible) :
    ∃ ψ : (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj (𝟙_ X.Modules)) ⊗ L ≅
        (Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
          (𝟙_ X.Modules) ▷ L) ≫ ψ.hom =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L := by
  obtain ⟨ψ, hψ⟩ := closedSubscheme_unit_tensor_hom_aux I L
  haveI : IsIso ψ := closedSubscheme_unit_tensor_isIso_aux I L hL ψ hψ
  exact ⟨asIso ψ, hψ⟩

#print axioms closedSubscheme_unit_tensor_aux

theorem projectiveGradedSectionMap_restriction_transport_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ) :
    ∃ τ : Γ((Scheme.Modules.pushforward (J.comap e.hom).subschemeι).obj
          ((Scheme.Modules.pullback (J.comap e.hom).subschemeι).obj
            ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)), ⊤) →
        Γ(projectiveFlatteningSections n J d, ⊤),
      Function.Surjective τ ∧
      ∀ f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d,
        τ ((((Scheme.Modules.pullbackPushforwardAdjunction (J.comap e.hom).subschemeι).unit.app
            ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)).app ⊤)
              (ProjSpace.polynomialTwistingSection Γ(S.left, ⊤) n d f)) =
          projectiveGradedSectionMap n J d f :=
  ProjectiveSubschemeTransport.restrictionTransport n J e hfst hsnd d

#print axioms projectiveGradedSectionMap_restriction_transport_aux

theorem projectiveGradedSectionMap_surjective_of_restriction_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ)
    (hres : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction (J.comap e.hom).subschemeι).unit.app
        ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)).app ⊤)) :
    Function.Surjective (projectiveGradedSectionMap n J d) := by
  obtain ⟨τ, hτs, hτ⟩ := projectiveGradedSectionMap_restriction_transport_aux n J e hfst hsnd d
  intro y
  obtain ⟨x, rfl⟩ := hτs y
  obtain ⟨s, rfl⟩ := hres x
  obtain ⟨f, rfl⟩ := projectiveTwistSection_surjective Γ(S.left, ⊤) n d s
  exact ⟨f, (hτ f).symm⟩

#print axioms projectiveGradedSectionMap_surjective_of_restriction_aux

/-- The map on sections of an isomorphism of modules is surjective. -/
theorem iso_app_surjective {X : Scheme.{u}} {A B : X.Modules} (e : A ≅ B) (U : X.Opens) :
    Function.Surjective (e.hom.app U) :=
  (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2

theorem projSpace_subscheme_restriction_surjective_eventually_aux
    (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).IdealSheafData) :
    ∃ c : ℕ, ∀ d ≥ c, Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
        ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤) := by
  let X := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
  let j := I.subschemeι
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  let O : X.Modules := 𝟙_ X.Modules
  haveI : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) O :=
    Scheme.Modules.isQuasicoherent_unit_module X
  haveI : SheafOfModules.IsFiniteType (R := X.ringCatSheaf) O :=
    Scheme.Modules.isFiniteType_unit_module X
  haveI : ((Scheme.Modules.pullback j).obj O).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent j O
  haveI : ((Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback j).obj O)).IsQuasicoherent :=
    Scheme.Modules.pushforward_isQuasicoherent_of_qcqs j _
  let G := (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj O)
  let φ : O ⟶ G := η.app O
  haveI : Epi φ := closedSubscheme_unit_epi_aux I
  obtain ⟨c, hc⟩ := @projSpace_twist_sections_surjective_eventually R _ _ n O G
    (Scheme.Modules.isQuasicoherent_unit_module X) (Scheme.Modules.isFiniteType_unit_module X)
    (Scheme.Modules.pushforward_isQuasicoherent_of_qcqs j _) φ ‹_›
  refine ⟨c, fun d hd => ?_⟩
  let L := (ProjSpace.twistingSheaf R n).tensorPow d
  obtain ⟨ψ, hψ⟩ := closedSubscheme_unit_tensor_aux I L
    (HilbertCohomologyInputsProofs.isInvertible_tensorPow
      (ProjSpace.isInvertible_twistingSheaf R n) d)
  have h : η.app L = (λ_ L).inv ≫ (η.app O ▷ L) ≫ ψ.hom := by
    rw [hψ, Iso.inv_hom_id_assoc]
  have hcomp : ⇑((η.app L).app ⊤) =
      ⇑(ψ.hom.app ⊤) ∘ ⇑((η.app O ▷ L).app ⊤) ∘ ⇑((λ_ L).inv.app ⊤) := by
    rw [h]
    rfl
  rw [hcomp]
  exact (iso_app_surjective ψ ⊤).comp ((hc d hd).comp (iso_app_surjective (λ_ L).symm ⊤))

#print axioms projSpace_subscheme_restriction_surjective_eventually_aux

theorem projectiveGradedSectionMap_surjective_eventually_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D, Function.Surjective (projectiveGradedSectionMap n J d) := by
  letI : IsNoetherianRing Γ(S.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let R := Γ(S.left, ⊤)
  letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  have h : IsPullback (ProjSpace.map ℂ R n) (ProjSpace.π R n ≫ S.left.isoSpec.inv)
      (degreeProjectiveSpace n).hom S.hom := by
    have h₀ := (Proj.isPullback_projMap (Fin (n + 1)) ℂ R).flip
    change IsPullback (Proj.projMap (Fin (n + 1)) ℂ R)
      (Proj.projToSpec (Fin (n + 1)) R ≫ S.left.isoSpec.inv)
      (Proj.projToSpec (Fin (n + 1)) ℂ) S.hom
    exact h₀.of_iso (Iso.refl _) (Iso.refl _) S.left.isoSpec.symm (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
        RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage])
  let e := h.isoPullback
  obtain ⟨c, hc⟩ := projSpace_subscheme_restriction_surjective_eventually_aux Γ(S.left, ⊤) n
    (J.comap e.hom)
  exact ⟨c, fun d hd =>
    projectiveGradedSectionMap_surjective_of_restriction_aux n J e h.isoPullback_hom_fst
      h.isoPullback_hom_snd d (hc d hd)⟩

#print axioms projectiveGradedSectionMap_surjective_eventually_aux

end ProjectiveGradedSectionSurjectiveProofs

end HodgeLean.Foundations.Library.Hilbert
