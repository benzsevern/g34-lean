module

public import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChange
public import HodgeLean.Foundations.Library.BaseChange.FieldExtensionCounit
public import Mathlib.LinearAlgebra.Dimension.Constructions

import HodgeLean.Foundations.Library.BaseChange.FlatCohomology
import HodgeLean.Foundations.Library.BaseChange.GeometricCechEquiv
import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Field extension comparisons for the projective degree bound -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Library.BaseChange

open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFieldTransferProofs

/-- Compare the global-section ranks of a quasi-coherent sheaf and its pullback.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source. -/
theorem globalSectionRank_fieldExtension_aux {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N) :
    Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward p).obj M, ⊤) =
      Module.finrank Γ(Spec (.of L), ⊤) Γ((pushforward pL).obj N, ⊤) := by
  let rankOverSpec {R : Type u} [Field R] {Y : Scheme.{u}}
      (f : Y ⟶ Spec (.of R)) (F : Y.Modules) :
      Module.finrank Γ(Spec (.of R), ⊤) Γ((pushforward f).obj F, ⊤) =
        Module.finrank R (sectionModuleOverBase f F ⊤) := by
    let ρ := Scheme.ΓSpecIso (.of R)
    let j : Γ((pushforward f).obj F, ⊤) ≃+ sectionModuleOverBase f F ⊤ := AddEquiv.refl _
    have hscalar : ∀ (r : Γ(Spec (.of R), ⊤)) (x : Γ((pushforward f).obj F, ⊤)),
        j (r • x) = ρ.hom r • j x := by
      intro r x
      have hρ : ρ.hom ≫ ρ.inv ≫ f.appLE ⊤ ⊤ le_top = f.app ⊤ := by
        rw [Iso.hom_inv_id_assoc]
        exact Scheme.Hom.appLE_eq_app _
      have happ : (ρ.inv ≫ f.appLE ⊤ ⊤ le_top).hom (ρ.hom r) = (f.app ⊤).hom r :=
        congrArg (fun φ => φ.hom r) hρ
      change _ = (ρ.inv ≫ f.appLE ⊤ ⊤ le_top).hom (ρ.hom r) • (show Γ(F, ⊤) from x)
      rw [happ]
      rfl
    exact congrArg Cardinal.toNat
      (rank_eq_of_equiv_equiv _ j ρ.commRingCatIsoToRingEquiv.bijective hscalar)
  have hbase := (LinearEquiv.ofBijective (geometricSectionComparison p pL h H.w M ⊤)
    (qcqsSections_flatBaseChange_bijective p pL h H M ⊤
      (isCompact_top_of_quasiCompact p) (isQuasiSeparated_top_of_quasiSeparated p))).finrank_eq
  rw [Module.finrank_baseChange, Scheme.Hom.preimage_top] at hbase
  let eTop := (toOModulePresheafHom pL e.hom).app (⊤ : XL.Opens)
  let eTopInv := (toOModulePresheafHom pL e.inv).app (⊤ : XL.Opens)
  have hleft : Function.LeftInverse eTopInv eTop := by
    intro x
    change (e.hom.app ⊤ ≫ e.inv.app ⊤) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  have hright : Function.RightInverse eTopInv eTop := by
    intro x
    change (e.inv.app ⊤ ≫ e.hom.app ⊤) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  have heTop : Function.Bijective eTop := ⟨hleft.injective, hright.surjective⟩
  exact (rankOverSpec p M).trans (hbase.trans
    ((LinearEquiv.ofBijective eTop heTop).finrank_eq.trans (rankOverSpec pL N).symm))

#print axioms globalSectionRank_fieldExtension_aux

/-- The affine section comparison intertwines pullback of a module morphism
with scalar extension of its map on sections.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source, and
naturality of the pullback–pushforward unit. -/
theorem geometricSections_fieldExtension_naturality_aux {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens) :
    let f := (toOModulePresheafHom p φ).app V
    let F := (toOModulePresheafHom pL ((Scheme.Modules.pullback h).map φ)).app (h ⁻¹ᵁ V)
    let cM := geometricSectionComparison p pL h H.w M V
    let cN := geometricSectionComparison p pL h H.w N V
    F.comp cM = cN.comp (f.baseChange L) := by
  let f := (toOModulePresheafHom p φ).app V
  let F := (toOModulePresheafHom pL ((Scheme.Modules.pullback h).map φ)).app (h ⁻¹ᵁ V)
  let g := F.comp (geometricSectionComparison p pL h H.w M V)
  let k := (geometricSectionComparison p pL h H.w N V).comp (f.baseChange L)
  change g = k
  refine LinearMap.ext fun t => TensorProduct.inductionOn t ?_ ?_
  · intro a s
    change F (geometricSectionComparison p pL h H.w M V (a ⊗ₜ[K] s)) =
      geometricSectionComparison p pL h H.w N V ((f.baseChange L) (a ⊗ₜ[K] s))
    have hm := geometricSectionComparison_tmul p pL h H.w M V a s
    have hn := geometricSectionComparison_tmul p pL h H.w N V a (f s)
    have hb : (f.baseChange L) (a ⊗ₜ[K] s) = a ⊗ₜ[K] f s :=
      LinearMap.baseChange_tmul (A := L) f a s
    have hu := congrArg (fun ψ : M ⟶ (Scheme.Modules.pushforward h).obj
      ((Scheme.Modules.pullback h).obj N) => ψ.app V s)
      ((pullbackPushforwardAdjunction h).unit_naturality φ)
    have hu' : F (((pullbackPushforwardAdjunction h).unit.app M).app V s) =
        (show sectionModuleOverBase pL ((Scheme.Modules.pullback h).obj N) (h ⁻¹ᵁ V)
         from ((pullbackPushforwardAdjunction h).unit.app N).app V (f s)) := hu
    exact (congrArg F hm).trans ((F.map_smul a _).trans
      ((congrArg (a • ·) hu').trans (hn.symm.trans
        (congrArg (geometricSectionComparison p pL h H.w N V) hb.symm))))
  · intro x y hx hy
    change g (x + y) = k (x + y)
    exact (g.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (k.map_add x y).symm)

#print axioms geometricSections_fieldExtension_naturality_aux

private theorem epi_of_fieldPullback_epi {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) [Epi ((Scheme.Modules.pullback h).map φ)] : Epi φ := by
  letI : IsAffineHom h :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip
      (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  letI : ((Scheme.Modules.pullback h).obj M).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent h M
  letI : ((Scheme.Modules.pullback h).obj N).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent h N
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective φ).mpr
  intro U y x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  let f := (toOModulePresheafHom p φ).app V
  let F := (toOModulePresheafHom pL ((Scheme.Modules.pullback h).map φ)).app (h ⁻¹ᵁ V)
  let cM := geometricSectionComparison p pL h H.w M V
  let cN := geometricSectionComparison p pL h H.w N V
  have hM := affine_geometricSectionComparison_bijective p pL h H M V hV
  have hN := affine_geometricSectionComparison_bijective p pL h H N V hV
  have square : F.comp cM = cN.comp (f.baseChange L) :=
    geometricSections_fieldExtension_naturality_aux p pL h H φ V
  have hF : Function.Surjective F :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen
      ((Scheme.Modules.pullback h).map φ) (h ⁻¹ᵁ V) (hV.preimage h)
  have hbase : Function.Surjective (f.baseChange L) := by
    intro t
    obtain ⟨u, hu⟩ := hF (cN t)
    obtain ⟨s, hs⟩ := hM.surjective u
    exact ⟨s, hN.injective ((LinearMap.congr_fun square s).symm.trans ((congrArg F hs).trans hu))⟩
  have hf : Function.Surjective f :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective K L f).mp hbase
  exact ⟨V, hVU, hxV, hf _⟩

/-- Reflect and preserve surjectivity of the relative evaluation map.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source. Surjectivity descends by faithful flatness. -/
theorem relativeCounit_epi_fieldExtension_impl {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N) :
    Epi ((pullbackPushforwardAdjunction p).counit.app M) ↔
      Epi ((pullbackPushforwardAdjunction pL).counit.app N) := by
  let F := Scheme.Modules.pullback h
  let η := (pullbackPushforwardAdjunction p).counit.app M
  let G := Scheme.Modules.pushforward pL ⋙ Scheme.Modules.pullback pL
  let ε := (pullbackPushforwardAdjunction pL).counit
  obtain ⟨b, hb⟩ := pullback_counit_fieldExtension p pL h H M
  have natural : G.map e.hom ≫ ε.app N = ε.app (F.obj M) ≫ e.hom := ε.naturality e.hom
  have comp : F.map η ≫ e.hom = (b ≪≫ G.mapIso e).hom ≫ ε.app N := by
    change F.map η ≫ e.hom = (b.hom ≫ G.map e.hom) ≫ ε.app N
    calc
      F.map η ≫ e.hom = b.hom ≫ (ε.app (F.obj M) ≫ e.hom) := by
        rw [hb, Category.assoc]
      _ = _ := by rw [← natural, Category.assoc]
  constructor
  · intro hη
    letI : Epi η := hη
    haveI : Epi (F.map η) := by
      letI : F.IsLeftAdjoint := (pullbackPushforwardAdjunction h).isLeftAdjoint
      exact Functor.map_epi F η
    have hc : Epi (F.map η ≫ e.hom) := epi_comp _ _
    rw [comp] at hc
    letI := hc
    exact epi_of_epi (b ≪≫ G.mapIso e).hom (ε.app N)
  · intro hε
    letI : Epi (ε.app N) := hε
    have hc : Epi ((b ≪≫ G.mapIso e).hom ≫ ε.app N) := epi_comp _ _
    rw [← comp] at hc
    have hηL : Epi (F.map η) := (epi_comp_iff_of_isIso (F.map η) e.hom).mp hc
    letI : ((pushforward p).obj M).IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs p M
    have hsource : ((Scheme.Modules.pullback p).obj ((pushforward p).obj M)).IsQuasicoherent :=
      HilbertFibreIdentificationProofs.pullback_isQuasicoherent p _
    exact @epi_of_fieldPullback_epi K L _ _ _ X XL p pL h H
      ((Scheme.Modules.pullback p).obj ((pushforward p).obj M)) M hsource inferInstance η hηL

#print axioms epi_of_fieldPullback_epi
#print axioms relativeCounit_epi_fieldExtension_impl

/-- Compare vanishing in a positive degree on all ordered affine covers.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source.
Cover independence uses Lemma 30.2.6 (01XD), checked against source. -/
theorem cechHSucc_vanishes_fieldExtension_iff_aux {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N)
    [IsSeparated p] [IsSeparated pL] (C₀ : X.OrderedAffineCover) (i : ℕ) :
    (∀ C : X.OrderedAffineCover, Subsingleton ((toOModulePresheaf p M).HSucc C i)) ↔
      (∀ C : XL.OrderedAffineCover, Subsingleton ((toOModulePresheaf pL N).HSucc C i)) := by
  letI : IsAffineHom h :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip
      (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  letI : ((Scheme.Modules.pullback h).obj M).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent h M
  let F := toOModulePresheaf p M
  let ML := (Scheme.Modules.pullback h).obj M
  have transport (C : X.OrderedAffineCover) :
      Subsingleton (F.HSucc C i) ↔
        Subsingleton ((toOModulePresheaf pL ML).HSucc (C.affinePullback h) i) := by
    obtain ⟨b⟩ := cohomology_flat_baseChange_equiv (A := L)
      (F.d C i) (F.d C (i + 1)) (F.d_comp_d C i)
    let c := b.trans (geometricCechHSuccEquiv p pL h H M C i)
    constructor
    · intro hC
      letI := (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right K L (N := F.HSucc C i)).2 hC
      exact c.symm.toEquiv.subsingleton
    · intro hC
      letI := hC
      exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right K L (N := F.HSucc C i)).1
        c.toEquiv.subsingleton
  constructor
  · intro hvan C
    have h₀ := (transport C₀).mp (hvan C₀)
    obtain ⟨b⟩ := orderedAffineCover_positive_cohomology_equiv pL ML (C₀.affinePullback h) C i
    letI := h₀
    exact CechSchemeIsoTransport.hSucc_subsingleton_of_iso pL e.symm C i
      b.symm.toEquiv.subsingleton
  · intro hvan C
    exact (transport C).mpr
      (CechSchemeIsoTransport.hSucc_subsingleton_of_iso pL e (C.affinePullback h) i
        (hvan (C.affinePullback h)))

#print axioms cechHSucc_vanishes_fieldExtension_iff_aux

end ProjectiveFieldTransferProofs
end HodgeLean.Foundations.Library.Hilbert
