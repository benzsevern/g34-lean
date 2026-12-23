module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitReduction
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Smooth_exists_lift_comp_eq_of_isNilpotent_of_isAffine
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_exists_monoidHom_pt_comp_eq_act_eq_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_one_of_forall_smul_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_tensor_inverse
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_eq_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_locally_of_pullback_section_trivial
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_pullback_squareZero
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Infinitesimal lifting of theta points -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open Polarisation Scheme.Modules MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaPtLift

open WeilModuliSmallLiftThetaOrbitReduction

/-- A finite étale point over a square-zero reduction has a unique lift over the base. -/
private theorem existsUnique_section_of_finite_etale {B B₀ : Type} [CommRing B] [CommRing B₀]
    (ψ : B →+* B₀) (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    {K : Scheme.{0}} (f : K ⟶ Spec (CommRingCat.of B)) [IsFinite f] [Etale f]
    (k₀ : Spec (CommRingCat.of B₀) ⟶ K)
    (hk₀ : k₀ ≫ f = Spec.map (CommRingCat.ofHom ψ)) :
    ∃! k : Spec (CommRingCat.of B) ⟶ K,
      k ≫ f = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom ψ) ≫ k = k₀ := by
  let J := RingHom.ker ψ
  have hJ : IsNilpotent J := ⟨2, hsq⟩
  let q := Spec.map (CommRingCat.ofHom ψ)
  let qJ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let e := ψ.quotientKerEquivOfSurjective hψ
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  let j' := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have hj : j ≫ qJ = q := by rw [← Spec.map_comp]; rfl
  have hjj' : j ≫ j' = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext b
    exact e.apply_symm_apply b
  have hkJ : (j' ≫ k₀) ≫ f = qJ ≫ 𝟙 _ := by
    have hkq : k₀ ≫ f = q := hk₀
    have he : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
      ext b
      exact e.symm_apply_apply b
    rw [Category.assoc, hkq, ← hj, ← Category.assoc, ← Spec.map_comp, he,
      Spec.map_id, Category.id_comp, Category.comp_id]
  letI : IsAffine K := isAffine_of_isAffineHom f
  obtain ⟨k, hk, hqk⟩ := Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine
    f J hJ (𝟙 _) (j' ≫ k₀) hkJ
  have hred : q ≫ k = k₀ := by
    rw [← hj, Category.assoc, hqk, ← Category.assoc, hjj', Category.id_comp]
  refine ⟨k, ⟨hk, hred⟩, ?_⟩
  rintro l ⟨hl, hl₀⟩
  change q ≫ l = k₀ at hl₀
  have hsq' : IsPullback q (𝟙 _) (𝟙 _) q :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id q).trans (Category.id_comp q).symm⟩
  have hq : Function.Surjective q.base :=
    (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker ψ hψ hJ
      (𝟙 _) (𝟙 _) q hsq').2.2.surjective
  let m := pullback.lift l k (hl.trans hk.symm)
  have hm : q ≫ m = k₀ ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simpa only [m, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id] using hl₀
    · simpa only [m, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id] using hred
  have hrange : Set.range m.base ⊆ Set.range (pullback.diagonal f).base := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hq x
    exact ⟨k₀.base y, congrArg (fun u => u.base y) hm.symm⟩
  let a := IsOpenImmersion.lift (pullback.diagonal f) m hrange
  have ha : a ≫ pullback.diagonal f = m := IsOpenImmersion.lift_fac _ _ hrange
  have hal : a = l := by
    simpa only [m, Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst]
      using congrArg (fun u => u ≫ pullback.fst f f) ha
  have hak : a = k := by
    simpa only [m, Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd]
      using congrArg (fun u => u ≫ pullback.snd f f) ha
  exact hal.symm.trans hak

/-- A theta point supplies a global line isomorphism on its translation fibre. -/
private theorem in_stabilizer_of_thetaPt {S R : Type} [CommRing S] [CommRing R]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (M : A.Modules) (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (θ : ThetaPt f L M t) : L.IsInStabilizer M t θ.pt := by
  have h : translate f L t θ.pt ≫ pullback.fst f t = L.mulRight t θ.pt :=
    pullback.lift_fst _ _ _
  exact Scheme.Modules.LocallyIsoOver.of_iso _
    ((Scheme.Modules.pullbackCongr h.symm).app M ≪≫
      (Scheme.Modules.pullbackComp (translate f L t θ.pt) (pullback.fst f t)).symm.app M ≪≫
      θ.iso)

/-- Theta reduction along a polarized pullback, retaining its compatibility with translation
points. -/
private theorem exists_thetaReduction_with_points {g d n : ℕ} {B B₀ : Type}
    [CommRing B] [CommRing B₀] (ψ : B →+* B₀)
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
    (a : Y.A ⟶ X.A) (ha : IsPullback a Y.f X.f (Spec.map (CommRingCat.ofHom ψ)))
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B₀))
      (x y : SchemeHomOver t Y.f), (Y.L.mul t x y).1 ≫ a =
        (X.L.mul (t ≫ Spec.map (CommRingCat.ofHom ψ))
          ⟨x.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, y.2]⟩).1)
    (c : (Scheme.Modules.pullback a).obj X.pol ≅ Y.pol) :
    ∃ r : ThetaOrbitReduction ψ X Y,
      ∀ θ, (r.theta θ).pt.1 ≫ a = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1 := by
  let t := 𝟙 (Spec (CommRingCat.of B))
  let t₀ := 𝟙 (Spec (CommRingCat.of B₀))
  let q := Spec.map (CommRingCat.ofHom ψ)
  let p := pullback.fst X.f t
  let p₀ := pullback.fst Y.f t₀
  letI : IsIso p := inferInstanceAs (IsIso (pullback.fst X.f (𝟙 _)))
  letI : IsIso p₀ := inferInstanceAs (IsIso (pullback.fst Y.f (𝟙 _)))
  let b := (p₀ ≫ a) ≫ inv p
  have hb₁ : b ≫ p = p₀ ≫ a := by
    simp only [b, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hX : p ≫ X.f = pullback.snd X.f t :=
    (pullback.condition (f := X.f) (g := t)).trans (Category.comp_id _)
  have hY : p₀ ≫ Y.f = pullback.snd Y.f t₀ :=
    (pullback.condition (f := Y.f) (g := t₀)).trans (Category.comp_id _)
  have htop : IsPullback b p₀ p a := IsPullback.of_vert_isIso ⟨hb₁⟩
  have hsq : IsPullback b (pullback.snd Y.f t₀) (pullback.snd X.f t) q := by
    simpa only [hX, hY] using htop.paste_vert ha
  let line := (Scheme.Modules.pullbackComp b p).app X.pol ≪≫
    (Scheme.Modules.pullbackCongr hb₁).app X.pol ≪≫
    (Scheme.Modules.pullbackComp p₀ a).symm.app X.pol ≪≫
    (Scheme.Modules.pullback p₀).mapIso c
  obtain ⟨β, hpt, hact, hscalar, _⟩ :=
    ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback ψ X.L Y.L a ha hmul
      X.pol Y.pol t t₀ ψ ((Category.comp_id q).trans (Category.id_comp q).symm) b hb₁ hsq.w line
  exact ⟨⟨b, hsq, line, β, hact, hscalar⟩, hpt⟩

/-- Invertible sheaves locally isomorphic over the base are isomorphic if their restrictions
to a section agree after square-zero reduction. -/
private theorem nonempty_iso_of_locallyIsoOver_of_section_reduction {B B₀ : Type}
    [CommRing B] [CommRing B₀] (ψ : B →+* B₀) (hψ : Function.Surjective ψ)
    (hsq : RingHom.ker ψ ^ 2 = ⊥) {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of B))
    (e : Spec (CommRingCat.of B) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ : ∀ r : B, Function.Surjective
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away r))))).appTop.hom)
    (L M : A.Modules) (hL : IsInvertible L) (hM : IsInvertible M)
    (hloc : LocallyIsoOver f L M)
    (η : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ψ) ≫ e)).obj L ≅
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ψ) ≫ e)).obj M) :
    Nonempty (L ≅ M) := by
  obtain ⟨P, hP, ⟨ev⟩⟩ := hM.exists_tensor_inverse
  let D := L ⊗ P
  have hD : IsInvertible D := hL.tensor hP
  have trivialize {T : Scheme.{0}} (u : T ⟶ A)
      (φ : (Scheme.Modules.pullback u).obj L ≅ (Scheme.Modules.pullback u).obj M) :
      (Scheme.Modules.pullback u).obj D ≅ 𝟙_ T.Modules :=
    pullbackTensorObjIso u L P ≪≫ (φ ⊗ᵢ Iso.refl _) ≪≫
      (pullbackTensorObjIso u M P).symm ≪≫ (Scheme.Modules.pullback u).mapIso ev ≪≫
      pullbackTensorUnitObjIso u
  have hDloc : LocallyIsoOver f D (𝟙_ A.Modules) := by
    intro s
    obtain ⟨U, hs, ⟨φ⟩⟩ := hloc s
    exact ⟨U, hs, ⟨trivialize (f ⁻¹ᵁ U).ι φ ≪≫ (pullbackTensorUnitObjIso _).symm⟩⟩
  let J := RingHom.ker ψ
  let q := Spec.map (CommRingCat.ofHom ψ)
  let qJ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let eqv := ψ.quotientKerEquivOfSurjective hψ
  let j := Spec.map (CommRingCat.ofHom eqv.symm.toRingHom)
  have hj : j ≫ q = qJ := by
    rw [← Spec.map_comp]
    congr 1
    ext b
    exact eqv.symm_apply_apply (Ideal.Quotient.mk J b)
  let E := (Scheme.Modules.pullback e).obj D
  have hEred : Nonempty ((Scheme.Modules.pullback qJ).obj E ≅
      SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ J))).ringCatSheaf) := by
    refine ⟨(pullbackComp qJ e).app D ≪≫ (pullbackCongr ?_).app D ≪≫
      (pullbackComp j (q ≫ e)).symm.app D ≪≫
      (Scheme.Modules.pullback j).mapIso (trivialize (q ≫ e) η) ≪≫ pullbackUnitIso j⟩
    rw [← hj, Category.assoc]
  have hE := IsInvertible.nonempty_iso_unit_of_pullback_squareZero J hsq E (hD.pullback e) hEred
  obtain ⟨δ⟩ := IsInvertible.nonempty_iso_of_locally_of_pullback_section_trivial f e he hΓ
    D (𝟙_ A.Modules) hD (isInvertible_unit A) hE ⟨pullbackTensorUnitObjIso e⟩ hDloc
  exact ⟨(ρ_ L).symm ≪≫ (Iso.refl L ⊗ᵢ (ev.symm ≪≫ (β_ M P))) ≪≫
    (α_ L P M).symm ≪≫ (δ ⊗ᵢ Iso.refl M) ≪≫ λ_ M⟩

private theorem homothety_naturality {A : Scheme.{0}} {L M : A.Modules}
    (v : Γ(A, ⊤)) (φ : L ⟶ M) : homothety L v ≫ φ = φ ≫ homothety M v := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  change φ.app U ((homothety L v).app U s) = (homothety M v).app U (φ.app U s)
  rw [homothety_app, homothety_app, Scheme.Modules.Hom.app_smul]

private theorem pullback_homothety {A A' : Scheme.{0}} (a : A' ⟶ A)
    (M : A.Modules) (v : Γ(A, ⊤)) :
    (Scheme.Modules.pullback a).map (homothety M v) =
      homothety ((Scheme.Modules.pullback a).obj M) (a.appTop.hom v) := by
  apply pullback_hom_ext
  intro U s
  rw [← pullbackLocalSection_app, homothety_app, pullbackLocalSection_smul, homothety_app]
  congr 1
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.naturality a (homOfLE (le_top (a := U))).op) v

private theorem homothetyIso_unique {A : Scheme.{0}} {M : A.Modules}
    (hM : IsInvertible M) (φ : M ≅ M) : ∃! u : Γ(A, ⊤)ˣ, homothetyIso M u = φ := by
  obtain ⟨v, hv⟩ := hM.exists_forall_app_eq_smul φ.hom
  obtain ⟨w, hw⟩ := hM.exists_forall_app_eq_smul φ.inv
  have hvw : w * v = 1 := by
    apply hM.eq_one_of_forall_smul_eq
    intro U s
    rw [map_mul, mul_smul, ← hv U s, ← hw U]
    change (φ.hom ≫ φ.inv).app U s = s
    rw [Iso.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  let u : Γ(A, ⊤)ˣ := ⟨v, w, (mul_comm v w).trans hvw, hvw⟩
  have hu : homothetyIso M u = φ := by
    apply Iso.ext
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    exact (homothety_app M v U s).trans (hv U s).symm
  refine ⟨u, hu, ?_⟩
  intro u' h
  have he : homothety M (u' : Γ(A, ⊤)) = homothety M (u : Γ(A, ⊤)) :=
    congrArg Iso.hom (h.trans hu.symm)
  have hratio : (u⁻¹ : Γ(A, ⊤)ˣ).val * u'.val = 1 := by
    apply hM.eq_one_of_forall_smul_eq
    intro U s
    change (homothety M ((u⁻¹ : Γ(A, ⊤)ˣ).val * u'.val)).app U s = s
    rw [homothety_mul, he, ← homothety_mul, Units.inv_mul, homothety_one,
      Scheme.Modules.Hom.id_app]
    rfl
  exact inv_mul_eq_one.mp (Units.ext hratio) |>.symm

private theorem pullbackComp_id_hom {A : Scheme.{0}} (a : A ⟶ A) (M : A.Modules) :
    (pullbackComp a (𝟙 A)).inv.app M ≫ (Scheme.Modules.pullback a).map ((pullbackId A).hom.app M) =
      eqToHom (by rw [Category.comp_id] :
        (Scheme.Modules.pullback (a ≫ 𝟙 A)).obj M = (Scheme.Modules.pullback a).obj M) := by
  have h := congrArg (fun T ↦ NatTrans.app T M) (pseudofunctor_left_unitality a)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at h
  rw [← Category.comp_id ((Scheme.Modules.pullback a).map ((pullbackId A).hom.app M))]
  exact h

private theorem pullbackComp_id_inv {A : Scheme.{0}} (a : A ⟶ A) (M : A.Modules) :
    (pullbackComp (𝟙 A) a).inv.app M ≫ (pullbackId A).hom.app ((Scheme.Modules.pullback a).obj M) =
      eqToHom (by rw [Category.id_comp] :
        (Scheme.Modules.pullback (𝟙 A ≫ a)).obj M = (Scheme.Modules.pullback a).obj M) := by
  have h := congrArg (fun T ↦ NatTrans.app T M) (pseudofunctor_right_unitality a)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at h
  rw [← Category.comp_id ((pullbackId A).hom.app ((Scheme.Modules.pullback a).obj M))]
  exact h

private theorem autOfIso_vertical_left {A : Scheme.{0}} (M : A.Modules)
    (e : A ≅ A) (φ : (Scheme.Modules.pullback e.hom).obj M ≅ M) (γ : M ≅ M) :
    fibration.autOfIso M (Iso.refl A) ((pullbackId A).app M ≪≫ γ) ≪≫ fibration.autOfIso M e φ =
      fibration.autOfIso M e (φ ≪≫ γ) := by
  rw [← fibration.autOfIso_trans M (Iso.refl A) e e (Category.id_comp _).symm]
  congr 1
  apply Iso.ext
  simp only [fibration.transIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Iso.refl_hom, Category.assoc, fibration.pullbackCongr_hom_app_eq_eqToHom]
  have hn := (pullbackId A).hom.naturality φ.hom
  rw [Functor.id_map] at hn
  rw [reassoc_of% hn, ← Category.assoc ((pullbackComp (𝟙 A) e.hom).inv.app M), pullbackComp_id_inv]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private theorem autOfIso_vertical_right {A : Scheme.{0}} (M : A.Modules)
    (e : A ≅ A) (φ : (Scheme.Modules.pullback e.hom).obj M ≅ M) (γ : M ≅ M) :
    fibration.autOfIso M e φ ≪≫ fibration.autOfIso M (Iso.refl A) ((pullbackId A).app M ≪≫ γ) =
      fibration.autOfIso M e ((Scheme.Modules.pullback e.hom).mapIso γ ≪≫ φ) := by
  rw [← fibration.autOfIso_trans M e (Iso.refl A) e (Category.comp_id _).symm]
  congr 1
  apply Iso.ext
  simp only [fibration.transIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Iso.refl_hom, Functor.map_comp, Category.assoc,
    fibration.pullbackCongr_hom_app_eq_eqToHom]
  rw [← Category.assoc ((pullbackComp e.hom (𝟙 A)).inv.app M), pullbackComp_id_hom]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

section Scalars

variable {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)}
  {L : RelativeGroupLaw B f} {M : A.Modules}

local notation "t" => 𝟙 (Spec (CommRingCat.of B))
local notation "P" => Functor.obj (Scheme.Modules.pullback (pullback.fst f t)) M

private theorem theta_eq_of_fields (θ η : ThetaPt f L M t) (hp : θ.pt = η.pt)
    (hφ : θ.toAut.asIso = η.toAut.asIso) : θ = η :=
  ThetaPt.toGrp_injective (Prod.ext (congrArg MulOpposite.op (Aut.ext hφ)) hp)

private theorem toAut_ofUnit (v : Γ(pullback f t, ⊤)ˣ) :
    (ThetaPt.ofUnit v : ThetaPt f L M t).toAut.asIso =
      fibration.autOfIso P (Iso.refl _) ((pullbackId _).app P ≪≫ homothetyIso P v) := by
  have aux (e : pullback f t ≅ pullback f t) (he : e.hom = 𝟙 _) :
      fibration.autOfIso P e (fibration.reflIso P e he ≪≫ homothetyIso P v) =
        fibration.autOfIso P (Iso.refl _) ((pullbackId _).app P ≪≫ homothetyIso P v) := by
    have hr : e = Iso.refl _ := Iso.ext he
    subst e
    congr 1
  exact aux _ (translate_one f L t)

private theorem ofUnit_mul (u v : Γ(pullback f t, ⊤)ˣ) :
    (ThetaPt.ofUnit (u * v) : ThetaPt f L M t) = ThetaPt.ofUnit u * ThetaPt.ofUnit v := by
  apply theta_eq_of_fields
  · simp only [ThetaPt.mul_pt, ThetaPt.ofUnit_pt, L.one_mul]
  · simp only [ThetaPt.toAut_mul, toAut_ofUnit, autOfIso_vertical_left]
    congr 1
    apply Iso.ext
    simp only [Iso.trans_hom, Category.assoc, homothetyIso, Units.val_mul, homothety_mul]

private theorem ofUnit_one :
    (ThetaPt.ofUnit (1 : Γ(pullback f t, ⊤)ˣ) : ThetaPt f L M t) = 1 := by
  have h := ofUnit_mul (L := L) (M := M) (1 : Γ(pullback f t, ⊤)ˣ) 1
  rw [one_mul] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

private theorem theta_mk_injective (x : SchemeHomOver t f) :
    Function.Injective (fun φ : (Scheme.Modules.pullback (translate f L t x)).obj P ≅ P ↦
      (⟨x, φ⟩ : ThetaPt f L M t)) := by
  intro α β h
  injection h

set_option maxHeartbeats 400000 in
private theorem existsUnique_ofUnit_of_pt_eq_one (hM : IsInvertible M)
    (θ : ThetaPt f L M t) (hθ : θ.pt = L.one t) :
    ∃! u : Γ(pullback f t, ⊤)ˣ, ThetaPt.ofUnit u = θ := by
  obtain ⟨x, α⟩ := θ
  change x = L.one t at hθ
  subst x
  let ρ := fibration.reflIso P (translateIso f L t (L.one t)) (translate_one f L t)
  obtain ⟨u, hu, uniq⟩ := homothetyIso_unique (hM.pullback (pullback.fst f t)) (ρ.symm ≪≫ α)
  refine ⟨u, ?_, ?_⟩
  · have h : ρ ≪≫ homothetyIso P u = α :=
      (congrArg (fun φ ↦ ρ ≪≫ φ) hu).trans (Iso.self_symm_id_assoc ρ α)
    exact congrArg (fun φ ↦ (⟨L.one t, φ⟩ : ThetaPt f L M t)) h
  · intro v hv
    change (⟨L.one t, ρ ≪≫ homothetyIso P v⟩ : ThetaPt f L M t) = ⟨L.one t, α⟩ at hv
    have e : ρ ≪≫ homothetyIso P v = α := theta_mk_injective (L := L) (M := M) (L.one t) hv
    exact uniq v ((Iso.symm_self_id_assoc ρ _).symm.trans (congrArg (fun φ ↦ ρ.symm ≪≫ φ) e))

private theorem commute_ofScalar (c : Bˣ) (θ : ThetaPt f L M t) :
    Commute (ThetaPt.ofScalar c) θ := by
  let v := Units.map (baseScalarHom f t).toMonoidHom c
  change ThetaPt.ofUnit v * θ = θ * ThetaPt.ofUnit v
  apply theta_eq_of_fields
  · simp only [ThetaPt.mul_pt, ThetaPt.ofUnit_pt, L.one_mul, L.mul_one]
  · simp only [ThetaPt.toAut_mul, toAut_ofUnit]
    let e := translateIso f L t θ.pt
    let γ := homothetyIso P v
    have hv : (translate f L t θ.pt).appTop.hom (v : Γ(pullback f t, ⊤)) = v := by
      change ((pullback.snd f t).appTop ≫ (translate f L t θ.pt).appTop).hom
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c) = _
      rw [← Scheme.Hom.comp_appTop, translate_snd] <;> rfl
    have hc : θ.iso ≪≫ γ = (Scheme.Modules.pullback e.hom).mapIso γ ≪≫ θ.iso := by
      apply Iso.ext
      change θ.iso.hom ≫ homothety P (v : Γ(pullback f t, ⊤)) =
        (Scheme.Modules.pullback (translate f L t θ.pt)).map (homothety P (v : Γ(pullback f t, ⊤))) ≫
          θ.iso.hom
      rw [pullback_homothety, hv, homothety_naturality]
    exact (autOfIso_vertical_left P e θ.iso γ).trans
      ((congrArg (fibration.autOfIso P e) hc).trans (autOfIso_vertical_right P e θ.iso γ).symm)

end Scalars

/-- The base scalars are central and identify the fibre over the identity translation. -/
private theorem exists_scalar_map {g d n : ℕ} {B : Type} [CommRing B]
    (X : PolarisedAbelianScheme g d n B) :
    ∃ s : Bˣ →* ThetaPt X.f X.L X.pol (𝟙 _),
      (∀ c, s c = ThetaPt.ofScalar c) ∧ Function.Injective s ∧
      (∀ c θ, Commute (s c) θ) ∧
      ∀ θ, θ.pt = X.L.one (𝟙 _) → ∃ c, s c = θ := by
  let t := 𝟙 (Spec (CommRingCat.of B))
  have hi : Spec.map (CommRingCat.ofHom (RingHom.id B)) = t := Spec.map_id _
  have hp : IsPullback (pullback.fst X.f t) (pullback.snd X.f t)
      X.f (Spec.map (CommRingCat.ofHom (RingHom.id B))) := by
    rw [hi]
    exact IsPullback.of_hasPullback X.f t
  have hbase : Function.Bijective (baseScalarHom X.f t) :=
    X.bundle.bijective_specIso_inv_comp_appTop_of_isPullback (RingHom.id B) _ _ hp
  let b := Units.map (baseScalarHom X.f t).toMonoidHom
  have hb : Function.Bijective b := Units.map_bijective hbase
  let s : Bˣ →* ThetaPt X.f X.L X.pol t :=
    { toFun := fun c ↦ ThetaPt.ofUnit (b c)
      map_one' := (congrArg ThetaPt.ofUnit (map_one b)).trans ofUnit_one
      map_mul' := fun c v ↦ (congrArg ThetaPt.ofUnit (map_mul b c v)).trans (ofUnit_mul _ _) }
  refine ⟨s, fun _ ↦ rfl, ?_, commute_ofScalar, ?_⟩
  · intro c v h
    obtain ⟨u, _, huniq⟩ := existsUnique_ofUnit_of_pt_eq_one X.pol_isInvertible
      (s c) (ThetaPt.ofUnit_pt _)
    exact hb.injective ((huniq (b c) rfl).trans (huniq (b v) h.symm).symm)
  · intro θ hθ
    obtain ⟨v, hv, _⟩ := existsUnique_ofUnit_of_pt_eq_one X.pol_isInvertible θ hθ
    obtain ⟨c, hc⟩ := hb.surjective v
    exact ⟨c, (congrArg ThetaPt.ofUnit hc).trans hv⟩

private theorem exists_unit_preimage {B B₀ : Type} [CommRing B] [CommRing B₀]
    (ψ : B →+* B₀) (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (v : B₀ˣ) : ∃ c : Bˣ, Units.map (ψ : B →* B₀) c = v := by
  obtain ⟨a, ha⟩ := hψ (v : B₀)
  let e := ψ.quotientKerEquivOfSurjective hψ
  have hEq : e (Ideal.Quotient.mk (RingHom.ker ψ) a) = (v : B₀) := ha
  have hu : IsUnit (Ideal.Quotient.mk (RingHom.ker ψ) a) := by
    rw [← e.symm_apply_apply (Ideal.Quotient.mk (RingHom.ker ψ) a), hEq]
    exact v.isUnit.map e.symm
  obtain ⟨c, hc⟩ := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hsq⟩).mp hu
  exact ⟨c, Units.ext ((congrArg ψ hc).trans ha)⟩

section Translation

variable {g d n : ℕ} {B B₀ : Type} [CommRing B] [CommRing B₀]
  (ψ : B →+* B₀) (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
  (a : Y.A ⟶ X.A)

local notation "q" => Spec.map (CommRingCat.ofHom ψ)
local notation "t₀" => 𝟙 (Spec (CommRingCat.of B₀))
local notation "t" => 𝟙 (Spec (CommRingCat.of B))
local notation "p₀" => pullback.fst Y.f t₀
local notation "f₀" => pullback.snd Y.f t₀

variable (ha : IsPullback a Y.f X.f (Spec.map (CommRingCat.ofHom ψ)))
  (hmul : ∀ {T : Scheme.{0}} (u : T ⟶ Spec (CommRingCat.of B₀))
    (x y : SchemeHomOver u Y.f), (Y.L.mul u x y).1 ≫ a =
      (X.L.mul (u ≫ Spec.map (CommRingCat.ofHom ψ))
        ⟨x.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, y.2]⟩).1)

include ha hmul in
private theorem mulRight_comp {R : Type} [CommRing R]
    (s : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B))
    (u : Spec (CommRingCat.of B₀) ⟶ Spec (CommRingCat.of R)) (hu : u ≫ s = q)
    (b : pullback Y.f t₀ ⟶ pullback X.f s) (hb₁ : b ≫ pullback.fst X.f s = p₀ ≫ a)
    (hb₂ : b ≫ pullback.snd X.f s = f₀ ≫ u)
    (x : SchemeHomOver s X.f) (x₀ : SchemeHomOver t₀ Y.f) (hx : x₀.1 ≫ a = u ≫ x.1) :
    b ≫ X.L.mulRight s x = Y.L.mulRight t₀ x₀ ≫ a := by
  have hb : b ≫ (pullback.snd X.f s ≫ s) = (f₀ ≫ t₀) ≫ q := by
    rw [← Category.assoc, hb₂, Category.assoc, hu, Category.comp_id]
  unfold RelativeGroupLaw.mulRight
  rw [hmul]
  have hn := X.L.mul_natural (pullback.snd X.f s ≫ s) ((f₀ ≫ t₀) ≫ q) b hb
    (X.L.fstPoint s) (X.L.sndPoint s x)
  have hfst : schemeHomOverComp b hb (X.L.fstPoint s) =
      (⟨(Y.L.fstPoint t₀).1 ≫ a, by
        rw [Category.assoc, ha.w, ← Category.assoc, (Y.L.fstPoint t₀).2]⟩ :
        SchemeHomOver ((f₀ ≫ t₀) ≫ q) X.f) := Subtype.ext hb₁
  have hsnd : schemeHomOverComp b hb (X.L.sndPoint s x) =
      (⟨(Y.L.sndPoint t₀ x₀).1 ≫ a, by
        rw [Category.assoc, ha.w, ← Category.assoc, (Y.L.sndPoint t₀ x₀).2]⟩ :
        SchemeHomOver ((f₀ ≫ t₀) ≫ q) X.f) := by
    apply Subtype.ext
    change b ≫ (pullback.snd X.f s ≫ x.1) = (f₀ ≫ x₀.1) ≫ a
    calc
      b ≫ (pullback.snd X.f s ≫ x.1) = (b ≫ pullback.snd X.f s) ≫ x.1 :=
        (Category.assoc _ _ _).symm
      _ = (f₀ ≫ u) ≫ x.1 := congrArg (· ≫ x.1) hb₂
      _ = f₀ ≫ (u ≫ x.1) := Category.assoc _ _ _
      _ = f₀ ≫ (x₀.1 ≫ a) := congrArg (f₀ ≫ ·) hx.symm
      _ = (f₀ ≫ x₀.1) ≫ a := (Category.assoc _ _ _).symm
  have hm := congrArg₂ (X.L.mul ((f₀ ≫ t₀) ≫ q)) hfst hsnd
  exact congrArg Subtype.val (hn.trans hm)

private def reduced_line_iso {R : Type} [CommRing R]
    (s : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B))
    (b : pullback Y.f t₀ ⟶ pullback X.f s) (hb₁ : b ≫ pullback.fst X.f s = p₀ ≫ a)
    (c : (Scheme.Modules.pullback a).obj X.pol ≅ Y.pol)
    (x : SchemeHomOver s X.f) (θ₀ : ThetaPt Y.f Y.L Y.pol t₀)
    (hb : b ≫ X.L.mulRight s x = Y.L.mulRight t₀ θ₀.pt ≫ a) :
    (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (X.L.mulRight s x)).obj X.pol) ≅
      (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst X.f s)).obj X.pol) := by
  let τ := translate Y.f Y.L t₀ θ₀.pt
  have hτ : τ ≫ p₀ = Y.L.mulRight t₀ θ₀.pt := pullback.lift_fst _ _ _
  have hτa : Y.L.mulRight t₀ θ₀.pt ≫ a = τ ≫ (p₀ ≫ a) :=
    (congrArg (· ≫ a) hτ.symm).trans (Category.assoc _ _ _)
  exact (pullbackComp b (X.L.mulRight s x)).app X.pol ≪≫
    (pullbackCongr (hb.trans hτa)).app X.pol ≪≫
    (pullbackComp τ (p₀ ≫ a)).symm.app X.pol ≪≫
    (Scheme.Modules.pullback τ).mapIso ((pullbackComp p₀ a).symm.app X.pol ≪≫
      (Scheme.Modules.pullback p₀).mapIso c) ≪≫ θ₀.iso ≪≫
    ((pullbackComp b (pullback.fst X.f s)).app X.pol ≪≫
      (pullbackCongr hb₁).app X.pol ≪≫ (pullbackComp p₀ a).symm.app X.pol ≪≫
      (Scheme.Modules.pullback p₀).mapIso c).symm

private theorem iso_of_pullback_of_isIso {A A' : Scheme.{0}} (b : A' ⟶ A) [IsIso b]
    {M N : A.Modules} (e : (Scheme.Modules.pullback b).obj M ≅
      (Scheme.Modules.pullback b).obj N) : Nonempty (M ≅ N) := by
  let comp := fun U : A.Modules ↦
    (pullbackComp (inv b) b).app U ≪≫
      (pullbackCongr (IsIso.inv_hom_id b)).app U ≪≫ (pullbackId A).app U
  exact ⟨(comp M).symm ≪≫ (Scheme.Modules.pullback (inv b)).mapIso e ≪≫ comp N⟩

include ha hmul in
private theorem reduced_in_stabilizer (c : (Scheme.Modules.pullback a).obj X.pol ≅ Y.pol)
    (θ₀ : ThetaPt Y.f Y.L Y.pol t₀) (x : SchemeHomOver q X.f) (hx : x.1 = θ₀.pt.1 ≫ a) :
    X.L.IsInStabilizer X.pol q x := by
  let b := p₀ ≫ ha.isoPullback.hom
  have hb₁ : b ≫ pullback.fst X.f q = p₀ ≫ a := by
    simp only [b, Category.assoc, IsPullback.isoPullback_hom_fst]
  have hb₂ : b ≫ pullback.snd X.f q = f₀ ≫ 𝟙 _ := by
    simp only [b, Category.assoc, IsPullback.isoPullback_hom_snd, Category.comp_id]
    exact pullback.condition.trans (Category.comp_id _)
  have hb := mulRight_comp ψ X Y a ha hmul q (𝟙 _) (Category.id_comp q) b hb₁ hb₂ x θ₀.pt
    (hx.symm.trans (Category.id_comp _).symm)
  letI : IsIso b := by dsimp only [b]; infer_instance
  obtain ⟨φ⟩ := iso_of_pullback_of_isIso b (reduced_line_iso X Y a q b hb₁ c x θ₀ hb)
  exact LocallyIsoOver.of_iso _ φ

include ha hmul in
private theorem exists_thetaPt_over_lifted_translation
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (c : (Scheme.Modules.pullback a).obj X.pol ≅ Y.pol)
    (x : SchemeHomOver t X.f) (hx : X.L.IsInStabilizer X.pol t x)
    (θ₀ : ThetaPt Y.f Y.L Y.pol t₀) (hpt : θ₀.pt.1 ≫ a = q ≫ x.1)
    (hun : (Y.L.one t₀).1 ≫ a = q ≫ (X.L.one t).1) :
    ∃ θ : ThetaPt X.f X.L X.pol t, θ.pt = x := by
  let p := pullback.fst X.f t
  let F := pullback.snd X.f t
  let e := pullback.lift (X.L.one t).1 (𝟙 _) ((X.L.one t).2.trans (Category.id_comp t).symm)
  let e₀ := pullback.lift (Y.L.one t₀).1 (𝟙 _) ((Y.L.one t₀).2.trans (Category.id_comp t₀).symm)
  let b : pullback Y.f t₀ ⟶ pullback X.f t :=
    pullback.lift (p₀ ≫ a) (f₀ ≫ q) (by
      rw [Category.assoc, ha.w, ← Category.assoc, pullback.condition]
      simp only [Category.comp_id])
  have hb₁ : b ≫ p = p₀ ≫ a := pullback.lift_fst _ _ _
  have hb₂ : b ≫ F = f₀ ≫ q := pullback.lift_snd _ _ _
  have he : e ≫ F = 𝟙 _ := pullback.lift_snd _ _ _
  have hep : e ≫ p = (X.L.one t).1 := pullback.lift_fst _ _ _
  have he₀p : e₀ ≫ p₀ = (Y.L.one t₀).1 := pullback.lift_fst _ _ _
  have he₀f : e₀ ≫ f₀ = 𝟙 _ := pullback.lift_snd _ _ _
  have heq : q ≫ e = e₀ ≫ b := by
    apply pullback.hom_ext
    · change (q ≫ e) ≫ p = (e₀ ≫ b) ≫ p
      simp only [Category.assoc, hep, hb₁, reassoc_of% he₀p, hun]
    · change (q ≫ e) ≫ F = (e₀ ≫ b) ≫ F
      simp only [Category.assoc, he, hb₂, reassoc_of% he₀f, Category.comp_id, Category.id_comp]
  have hb := mulRight_comp ψ X Y a ha hmul t q (Category.comp_id q) b hb₁ hb₂ x θ₀.pt hpt
  let M := (Scheme.Modules.pullback p).obj X.pol
  let N := (Scheme.Modules.pullback (X.L.mulRight t x)).obj X.pol
  have η : (Scheme.Modules.pullback (q ≫ e)).obj N ≅
      (Scheme.Modules.pullback (q ≫ e)).obj M :=
    (pullbackCongr heq).app N ≪≫ (pullbackComp e₀ b).symm.app N ≪≫
      (Scheme.Modules.pullback e₀).mapIso (reduced_line_iso X Y a t b hb₁ c x θ₀ hb) ≪≫
      (pullbackComp e₀ b).app M ≪≫ (pullbackCongr heq.symm).app M
  have hΓ (z : B) : Function.Surjective
      (pullback.snd F (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away z))))).appTop.hom := by
    let u := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away z)))
    have hpb : IsPullback (pullback.fst F u ≫ p) (pullback.snd F u) X.f u := by
      have H := (IsPullback.of_hasPullback F u).paste_horiz (IsPullback.of_hasPullback X.f t)
      simpa only [Category.comp_id] using H
    have hv := X.bundle.bijective_specIso_inv_comp_appTop_of_isPullback
      (algebraMap B (Localization.Away z)) (pullback.snd F u) _ hpb
    intro y
    obtain ⟨z', hz'⟩ := hv.surjective y
    exact ⟨_, hz'⟩
  obtain ⟨δ⟩ := nonempty_iso_of_locallyIsoOver_of_section_reduction ψ hψ hsq F e he hΓ N M
    (X.pol_isInvertible.pullback _) (X.pol_isInvertible.pullback _) hx η
  have hτ : translate X.f X.L t x ≫ p = X.L.mulRight t x := pullback.lift_fst _ _ _
  exact ⟨⟨x, (pullbackComp (translate X.f X.L t x) p).app X.pol ≪≫
    (pullbackCongr hτ).app X.pol ≪≫ δ⟩, rfl⟩

end Translation

/-- A finite étale translation stabilizer allows lifts of theta points along a square-zero
quotient. The kernel of reduction consists of the principal scalars.
The relative inputs are the FLT port at `6e837e75`:
`GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer`
(closed representability of the translation stabilizer) and
`AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback`
(reduction of theta points compatible with their translation points). Formal étaleness
of the stabilizer enters through the infinitesimal lifting statement
`AlgebraicGeometry.Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine` (same port),
with uniqueness from the open diagonal and
`AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker`.
Source: Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
§1, pp. 289–290, for the theta extension of `H(L)` by the scalars (checked against source),
and pp. 297–298 for its representation on sections. -/
public theorem exists_lift_with_scalar_kernel {g d n : ℕ} {B B₀ : Type}
    [CommRing B] [IsNoetherianRing B] [CommRing B₀] (ψ : B →+* B₀)
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y)
    (hfinite : ∀ {K : Scheme.{0}} (i : K ⟶ X.A), IsClosedImmersion i →
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
        (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) →
      IsFinite (i ≫ X.f) ∧ Etale (i ≫ X.f)) :
    ∃ (r : ThetaOrbitReduction ψ X Y) (s : Bˣ →* ThetaPt X.f X.L X.pol (𝟙 _)),
      (∀ c, s c = ThetaPt.ofScalar c) ∧ Function.Injective s ∧
      (∀ c θ, Commute (s c) θ) ∧
      (∀ θ, r.theta θ = 1 → ∃ c : Bˣ, ψ (c : B) = 1 ∧ s c = θ) ∧
      Function.Surjective r.theta := by
  obtain ⟨a, ha, hmul, _, ⟨c⟩⟩ := hpb
  obtain ⟨r, hpt⟩ := exists_thetaReduction_with_points ψ X Y a ha hmul c
  obtain ⟨K, i, hi, hrep⟩ :=
    WeilModuliSmallLiftStabilizerTorsion.exists_closed_polarisation_stabilizer X
  letI : IsClosedImmersion i := hi
  obtain ⟨hf, he⟩ := hfinite i hi hrep
  letI : IsFinite (i ≫ X.f) := hf
  letI : Etale (i ≫ X.f) := he
  obtain ⟨s, hs, hsi, hsc, hsf⟩ := exists_scalar_map X
  obtain ⟨s₀, hs₀, hs₀i, _, hs₀f⟩ := exists_scalar_map Y
  let q := Spec.map (CommRingCat.ofHom ψ)
  let t := 𝟙 (Spec (CommRingCat.of B))
  let t₀ := 𝟙 (Spec (CommRingCat.of B₀))
  have hun : (Y.L.one t₀).1 ≫ a = q ≫ (X.L.one t).1 := by
    simpa only [map_one, ThetaPt.one_pt] using hpt 1
  have hred (v : Bˣ) : r.theta (s v) = s₀ (Units.map (ψ : B →* B₀) v) := by
    rw [hs, hs₀, r.scalar]
  refine ⟨r, s, hs, hsi, hsc, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨k, hk⟩ := (hrep t θ.pt).mpr (in_stabilizer_of_thetaPt X.L X.pol t θ)
    obtain ⟨k₁, hk₁⟩ := (hrep t (X.L.one t)).mpr (X.L.isInStabilizer_one X.pol t)
    have hkf : k ≫ (i ≫ X.f) = t := by rw [← Category.assoc, hk, θ.pt.2]
    have hk₁f : k₁ ≫ (i ≫ X.f) = t := by rw [← Category.assoc, hk₁, (X.L.one t).2]
    have hq₁ : (q ≫ k₁) ≫ (i ≫ X.f) = q := by rw [Category.assoc, hk₁f, Category.comp_id]
    have hqk : q ≫ k = q ≫ k₁ := by
      apply (cancel_mono i).mp
      calc
        (q ≫ k) ≫ i = q ≫ θ.pt.1 :=
          (Category.assoc _ _ _).trans (congrArg (q ≫ ·) hk)
        _ = (r.theta θ).pt.1 ≫ a := (hpt θ).symm
        _ = (Y.L.one t₀).1 ≫ a := congrArg (fun η : ThetaPt Y.f Y.L Y.pol t₀ ↦ η.pt.1 ≫ a) hθ
        _ = q ≫ (X.L.one t).1 := hun
        _ = (q ≫ k₁) ≫ i := (congrArg (q ≫ ·) hk₁.symm).trans (Category.assoc _ _ _).symm
    obtain ⟨l, _, hl⟩ := existsUnique_section_of_finite_etale ψ hψ hsq (i ≫ X.f) (q ≫ k₁) hq₁
    have hkk₁ : k = k₁ := (hl k ⟨hkf, hqk⟩).trans (hl k₁ ⟨hk₁f, rfl⟩).symm
    have ht : θ.pt = X.L.one t := by
      apply Subtype.ext
      rw [← hk, hkk₁, hk₁]
    obtain ⟨v, hv⟩ := hsf θ ht
    have hm : Units.map (ψ : B →* B₀) v = 1 := hs₀i (by rw [← hred, hv, hθ, map_one])
    exact ⟨v, congrArg Units.val hm, hv⟩
  · intro θ₀
    let x₀ : SchemeHomOver q X.f := ⟨θ₀.pt.1 ≫ a, by
      rw [Category.assoc, ha.w, ← Category.assoc, θ₀.pt.2, Category.id_comp]⟩
    obtain ⟨k₀, hk₀⟩ := (hrep q x₀).mpr (reduced_in_stabilizer ψ X Y a ha hmul c θ₀ x₀ rfl)
    have hk₀f : k₀ ≫ (i ≫ X.f) = q := by rw [← Category.assoc, hk₀, x₀.2]
    obtain ⟨k, ⟨hk, hqk⟩, _⟩ := existsUnique_section_of_finite_etale ψ hψ hsq
      (i ≫ X.f) k₀ hk₀f
    let x : SchemeHomOver t X.f := ⟨k ≫ i, (Category.assoc _ _ _).trans hk⟩
    have hx := (hrep t x).mp ⟨k, rfl⟩
    have hqx : θ₀.pt.1 ≫ a = q ≫ x.1 := by
      change x₀.1 = q ≫ k ≫ i
      rw [← Category.assoc, hqk]
      exact hk₀.symm
    obtain ⟨θ, hθ⟩ := exists_thetaPt_over_lifted_translation ψ X Y a ha hmul hψ hsq c x hx θ₀ hqx hun
    have hpts : (r.theta θ).pt = θ₀.pt := by
      apply Subtype.ext
      apply ha.hom_ext
      · rw [hpt θ, hθ, hqx]
      · exact (r.theta θ).pt.2.trans θ₀.pt.2.symm
    let η := θ₀ / r.theta θ
    have hη : η.pt = Y.L.one t₀ := by
      change ThetaPt.ptHom (θ₀ / r.theta θ) = 1
      have hp : ThetaPt.ptHom θ₀ = ThetaPt.ptHom (r.theta θ) := hpts.symm
      rw [map_div]
      exact div_eq_one.mpr hp
    obtain ⟨v, hv⟩ := hs₀f η hη
    obtain ⟨u, hu⟩ := exists_unit_preimage ψ hψ hsq v
    refine ⟨s u * θ, ?_⟩
    rw [map_mul, hred, hu, hv]
    exact div_mul_cancel _ _

#print axioms existsUnique_section_of_finite_etale
#print axioms in_stabilizer_of_thetaPt
#print axioms exists_thetaReduction_with_points
#print axioms nonempty_iso_of_locallyIsoOver_of_section_reduction
#print axioms exists_scalar_map
#print axioms exists_lift_with_scalar_kernel

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaPtLift
