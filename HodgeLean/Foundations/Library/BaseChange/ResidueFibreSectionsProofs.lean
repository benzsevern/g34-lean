module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveH1BaseChange
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishing
public import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
public import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
public import HodgeLean.Foundations.Library.BaseChange.PullbackCoverFiniteModel
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Localization.SectionLocalization

/-! # Statement: the residue fibre of a pushforward in degree zero

Two statements for `ResidueFibreSections`.

* `pushforward_isQuasicoherent_of_qcqs_aux`, quasicoherence of the pushforward along a
  quasi-compact quasi-separated morphism. Route: main already has this argument for
  `Scheme.{0}` as the private `basicOpenLocalization_qcqsPushforward`
  (`Hilbert/GrassmannianDegreeQuotientProofs.lean:150`, used with
  `isQuasicoherent_of_basicOpenLocalization` at line 275), on top of the universe-general
  ported `basicOpenLocalization_of_isQuasicoherent_of_qcqs` (`SectionLocalization.lean:234`);
  generalize that body to `Scheme.{u}` and conclude with
  `isQuasicoherent_of_basicOpenLocalization`, then replace the private copy by this statement.
  The mathematics: the question is local on `Y`, so reduce to an
  affine open `V ⊆ Y`; `g ⁻¹ᵁ V` is quasi-compact and quasi-separated, so it has a finite
  affine cover whose pairwise intersections have finite affine covers; sections of `M` over
  `g ⁻¹ᵁ D(a)` are then the localization at `a` of sections over `g ⁻¹ᵁ V` (the sheaf
  sequence over the cover is an equalizer of finite products, and localization is exact), which
  is main's criterion `isQuasicoherent_of_basicOpenLocalization`
  (`AffinePushforwardLocalization.lean`, used there for an affine `g`). Mathlib's ring-level
  form is `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`; main's
  `qcqsSections_flatBaseChange_bijective` (`AffineSectionBaseChange.lean:50`) is the module
  form for a flat base change, and a localization is flat.
* `residueFibre_sections_finrank_of_fibre_H1_aux`, degree-zero cohomology and base change at
  a residue point. Route: put `R = Γ(S, ⊤)`, `f = g ≫ S.isoSpec.hom` and let `𝔭` be the prime
  of `y`. Unit 2a (`residueFibre_specResidueField_iso`) gives `ε : κ(𝔭) ≃ κ(y)` and the
  identification of `pullback g (S.fromSpecResidueField y)` with `X ×_R κ(𝔭)`; the cartesian
  square `sq y` identifies that pullback with `Xf y`. For every prime `𝔭'`, the point
  `S.isoSpec.inv 𝔭'` has prime `𝔭'`, so `hfib` at that point, moved by unit 4's
  `cech_HSucc_subsingleton_of_pullback_iso` along these identifications and `φ`, gives the
  fibre `H¹` hypothesis of main's `projective_flat_H1_baseChange_aux`
  (`ProjectiveH1BaseChange.lean:22`). Its conclusion at `A = κ(𝔭)` is that
  `κ(𝔭) ⊗_R Γ(X, M) → Γ(X ×_R κ(𝔭), fst^* M)` is bijective. The left side of the statement is
  `κ(y) ⊗_R Γ(X, M)` (the sections of `g_* M` on `⊤` are the sections of `M` on `g ⁻¹ᵁ ⊤ = ⊤`,
  and `Γ(Spec κ(y), ⊤) ≅ κ(y)` as `R`-algebras through `ε`), and the right side is
  `Γ(Xf y, Mf y)`, carried to `Γ(X ×_R κ(𝔭), fst^* M)` by the same identifications; a
  semilinear bijection along the field isomorphism `ε` keeps `finrank`.
-/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules
universe u

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

/-- The pushforward of a quasicoherent sheaf along a quasi-compact quasi-separated morphism is
quasicoherent. -/
theorem pushforward_isQuasicoherent_of_qcqs_aux {X Y : Scheme.{u}} (g : X ⟶ Y)
    [QuasiCompact g] [QuasiSeparated g] (M : X.Modules) [M.IsQuasicoherent] :
    ((pushforward g).obj M).IsQuasicoherent := by
  refine isQuasicoherent_of_basicOpenLocalization _ (fun U a => ?_)
  have h := basicOpenLocalization_of_isQuasicoherent_of_qcqs M
    (g.isCompact_preimage U.2.isCompact) (g.isQuasiSeparated_preimage U.2.isQuasiSeparated)
    (g.app U.1 a)
  unfold BasicOpenLocalization at h ⊢
  have ht (V : X.Opens) (hle : V ≤ g ⁻¹ᵁ U.1)
      (he : X.basicOpen (g.app U.1 a) = V) :
      (∀ x : Γ(M, V), ∃ (n : ℕ) (y : Γ(M, g ⁻¹ᵁ U.1)),
        M.presheaf.map (homOfLE hle).op y =
          X.presheaf.map (homOfLE hle).op ((g.app U.1 a) ^ n) • x) ∧
      (∀ y : Γ(M, g ⁻¹ᵁ U.1), M.presheaf.map (homOfLE hle).op y = 0 →
        ∃ n : ℕ, (g.app U.1 a) ^ n • y = 0) := by
    subst V
    exact h
  have h' := ht (g ⁻¹ᵁ Y.basicOpen a)
    ((TopologicalSpace.Opens.map g.base).map (homOfLE (Y.basicOpen_le a))).le
    (Scheme.preimage_basicOpen g a).symm
  have hnat (n : ℕ) :
      X.presheaf.map ((TopologicalSpace.Opens.map g.base).map
          (homOfLE (Y.basicOpen_le a))).op ((g.app U.1 a) ^ n) =
        g.app (Y.basicOpen a)
          (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op (a ^ n)) := by
    rw [← map_pow]
    exact congrArg (fun k : Γ(Y, U.1) ⟶ Γ(X, g ⁻¹ᵁ Y.basicOpen a) => k (a ^ n))
      (g.naturality (homOfLE (Y.basicOpen_le a)).op).symm
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := h'.1 (show Γ(M, g ⁻¹ᵁ Y.basicOpen a) from x)
    refine ⟨n, y, ?_⟩
    change M.presheaf.map _ y =
      g.app (Y.basicOpen a) (Y.presheaf.map _ (a ^ n)) •
        (show Γ(M, g ⁻¹ᵁ Y.basicOpen a) from x)
    rw [← hnat]
    exact hy
  · intro y hy
    obtain ⟨n, hn⟩ := h'.2 (show Γ(M, g ⁻¹ᵁ U.1) from y) hy
    refine ⟨n, ?_⟩
    change g.app U.1 (a ^ n) • (show Γ(M, g ⁻¹ᵁ U.1) from y) = 0
    rw [map_pow]
    exact hn

/-- Degree-zero cohomology and base change at a residue point: for a projective family over
an affine Noetherian base, flat sections and vanishing fibre `H¹` at every point give
`dim κ(y) ⊗ Γ(X, M) = dim Γ(X_y, M_y)`. -/
theorem residueFibre_sections_finrank_of_fibre_H1_aux
    {S X : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (g : X ⟶ S) [IsProjective (g ≫ S.isoSpec.hom)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat Γ(S, ⊤) (sectionModuleOverBase (g ≫ S.isoSpec.hom) M U))
    (Xf : S → Scheme.{u}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (Mf : ∀ y, (Xf y).Modules) (φ : ∀ y, Nonempty ((pullback (af y)).obj M ≅ Mf y))
    (hfib : ∀ (y : S) (K : (Xf y).OrderedAffineCover),
      Subsingleton ((toOModulePresheaf (R := S.residueField y) (gf y) (Mf y)).HSucc K 0))
    (y : S) :
    letI : Algebra Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤) :=
      ((S.fromSpecResidueField y).appLE ⊤ ⊤ le_top).hom.toAlgebra
    Module.finrank Γ(Spec (S.residueField y), ⊤)
        (Γ(Spec (S.residueField y), ⊤) ⊗[Γ(S, ⊤)] Γ((pushforward g).obj M, ⊤)) =
      Module.finrank Γ(Spec (S.residueField y), ⊤) Γ((pushforward (gf y)).obj (Mf y), ⊤) := by
  letI : Algebra Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤) :=
    ((S.fromSpecResidueField y).appLE ⊤ ⊤ le_top).hom.toAlgebra
  -- the fibre hypothesis on the fibres `X ×_R κ(𝔭)`, on the pulled-back finite cover
  obtain ⟨K0, -⟩ := projective_flat_finite_model_on_pullback_cover (g ≫ S.isoSpec.hom) M hflat
  have hH1 : ∀ p : PrimeSpectrum Γ(S, ⊤), Subsingleton ((toOModulePresheaf
      (Limits.pullback.snd (g ≫ S.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) p.asIdeal.ResidueField))
      ((pullback (Limits.pullback.fst (g ≫ S.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) p.asIdeal.ResidueField))).obj M)).HSucc
      (K0.affinePullback (Limits.pullback.fst (g ≫ S.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) p.asIdeal.ResidueField))) 0) := by
    intro p
    have hp : S.isoSpec.hom (S.isoSpec.inv p) = p := by
      first
      | (change (S.isoSpec.inv ≫ S.isoSpec.hom) p = p; rw [Iso.inv_hom_id]; rfl)
      | (simp only [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, Iso.inv_hom_id]; rfl)
      | (simp; done)
    obtain ⟨_, e, he1, -⟩ :=
      HodgeLean.Foundations.Library.Hilbert.residueFibre_specResidueField_iso g
        (S.isoSpec.inv p) p hp
    have hfst : ((sq (S.isoSpec.inv p)).isoPullback ≪≫ e).hom ≫
        Limits.pullback.fst _ _ = af (S.isoSpec.inv p) := by
      rw [Iso.trans_hom, Category.assoc, he1, IsPullback.isoPullback_hom_fst]
    obtain ⟨φ'⟩ := φ (S.isoSpec.inv p)
    exact cech_HSucc_subsingleton_of_pullback_iso (B := S.residueField (S.isoSpec.inv p))
      _ (gf (S.isoSpec.inv p)) ((sq (S.isoSpec.inv p)).isoPullback ≪≫ e) _ _
      ((pullbackComp _ _).app M ≪≫ (pullbackCongr hfst).app M ≪≫ φ') _ 0 (hfib _ _)
  -- degree-zero base change at `A = Γ(Spec κ(y), ⊤)`
  have hb := (projective_flat_H1_baseChange_aux (g ≫ S.isoSpec.hom) M hflat
    (fun p => K0.affinePullback (Limits.pullback.fst _ _)) hH1).2.2
    Γ(Spec (S.residueField y), ⊤)
  -- the residue fibre `Xf y` is main's fibre over `Spec Γ(Spec κ(y), ⊤)`
  have hsq : S.fromSpecResidueField y ≫ S.isoSpec.hom =
      (Spec (S.residueField y)).isoSpec.hom ≫
        Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤) := by
    rw [← Scheme.isoSpec_hom_naturality]
    congr 1
  have hpb : IsPullback (af y) (gf y ≫ (Spec (S.residueField y)).isoSpec.hom)
      (g ≫ S.isoSpec.hom)
      (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤)) :=
    (sq y).of_iso (Iso.refl _) (Iso.refl _) (Spec (S.residueField y)).isoSpec S.isoSpec
      (by simp) (by simp) (by simp) hsq
  have hfst : hpb.isoPullback.hom ≫ Limits.pullback.fst _ _ = af y :=
    IsPullback.isoPullback_hom_fst _
  have hsnd : hpb.isoPullback.hom ≫ Limits.pullback.snd _ _ =
      gf y ≫ (Spec (S.residueField y)).isoSpec.hom :=
    IsPullback.isoPullback_hom_snd _
  obtain ⟨φy⟩ := φ y
  let ψ := CechSchemeIsoTransport.isoPushforwardOfPullbackIso hpb.isoPullback
    ((pullback (Limits.pullback.fst (g ≫ S.isoSpec.hom)
      (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤)))).obj M)
    ((pullbackComp _ _).app M ≪≫ (pullbackCongr hfst).app M ≪≫ φy)
  -- native sections over `⊤` are the sections over the base `Spec Γ(Z, ⊤)`
  have eNat : ∀ (Z : Scheme.{u}) (N : Z.Modules),
      Γ(N, ⊤) ≃ₗ[Γ(Z, ⊤)] sectionModuleOverBase Z.toSpecΓ N ⊤ := fun Z N =>
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        have hk : Z.toSpecΓ.constToPresheaf.app (Opposite.op ⊤) = 𝟙 Γ(Z, ⊤) := by
          change (Scheme.ΓSpecIso Γ(Z, ⊤)).inv ≫ Z.toSpecΓ.appLE ⊤ ⊤ le_top = 𝟙 _
          rw [show Z.toSpecΓ.appLE ⊤ ⊤ le_top = Z.toSpecΓ.appTop from
            Scheme.Hom.appLE_eq_app _, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
        change r • (show Γ(N, ⊤) from x) =
          (Z.toSpecΓ.constToPresheaf.app (Opposite.op ⊤)).hom r • (show Γ(N, ⊤) from x)
        rw [hk]
        rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- equal coefficient maps give the same section modules
  have eCongr : ∀ {c₁ c₂ : Xf y ⟶ Spec (.of Γ(Spec (S.residueField y), ⊤))}, c₁ = c₂ →
      sectionModuleOverBase c₁ (Mf y) ⊤ ≃ₗ[Γ(Spec (S.residueField y), ⊤)]
        sectionModuleOverBase c₂ (Mf y) ⊤ := by
    rintro c₁ c₂ rfl
    exact LinearEquiv.refl _ _
  -- the isomorphism `ψ` on sections over `⊤`, linear over the base
  let eψ : sectionModuleOverBase (Limits.pullback.snd (g ≫ S.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤)))
        ((pullback (Limits.pullback.fst (g ≫ S.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤)))).obj M) ⊤
        ≃ₗ[Γ(Spec (S.residueField y), ⊤)]
      sectionModuleOverBase (Limits.pullback.snd (g ≫ S.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤)))
        ((pushforward hpb.isoPullback.hom).obj (Mf y)) ⊤ :=
    AddEquiv.toLinearEquiv (((Scheme.Modules.toPresheaf _).mapIso ψ).app
      (Opposite.op ⊤)).addCommGroupIsoToAddEquiv
      (fun a x => Hom.app_smul ψ.hom _ x)
  have hsnd' : hpb.isoPullback.hom ≫ Limits.pullback.snd _ _ =
      gf y ≫ (Spec (S.residueField y)).toSpecΓ := hsnd
  exact (LinearEquiv.baseChange Γ(S, ⊤) Γ(Spec (S.residueField y), ⊤) _ _
      ((eNat S ((pushforward g).obj M)).trans
        (pushforwardSectionsEquiv (R := Γ(S, ⊤)) g S.toSpecΓ M ⊤))).finrank_eq.trans
    ((LinearEquiv.ofBijective _ hb).finrank_eq.trans (eψ.finrank_eq.trans
      ((pushforwardSectionsEquiv (R := Γ(Spec (S.residueField y), ⊤)) hpb.isoPullback.hom _
        (Mf y) ⊤).finrank_eq.trans ((eCongr hsnd').finrank_eq.trans
        ((pushforwardSectionsEquiv (R := Γ(Spec (S.residueField y), ⊤)) (gf y)
          (Spec (S.residueField y)).toSpecΓ (Mf y) ⊤).symm.finrank_eq.trans
          (eNat (Spec (S.residueField y)) ((pushforward (gf y)).obj (Mf y))).symm.finrank_eq)))))

end AlgebraicGeometry.Scheme.Modules
