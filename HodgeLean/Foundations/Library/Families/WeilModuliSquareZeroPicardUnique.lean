module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Basic.Complex.Basic
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
import all HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardRoot
import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroFrames
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorFrames
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_dual_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_iso_app_eq_of_isFrameOn_of_eq_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_CategoryTheory_MonoidalCategory_nonempty_iso_of_tensor_iso_tensorUnit

/-! # Comparison of tensor-square roots across a square-zero immersion -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace
open Scheme.Modules Scheme.Modules.GlueOfCocycle
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardUnique

variable {X Y : Scheme.{0}}

private noncomputable abbrev res {L : Y.Modules} {U V : Y.Opens} (h : V ≤ U)
    (s : Γ(L, U)) : Γ(L, V) :=
  L.presheaf.map (homOfLE h).op s

private theorem res_res {L : Y.Modules} {U V W : Y.Opens} (h : V ≤ U) (k : W ≤ V)
    (s : Γ(L, U)) : res k (res h s) = res (k.trans h) s := by
  change L.presheaf.map (homOfLE k).op (L.presheaf.map (homOfLE h).op s) = _
  rw [← CategoryTheory.comp_apply, ← L.presheaf.map_comp]
  rfl

private theorem exists_scalar_root {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (hsq : ∀ x, q x = 0 → x ^ 2 = 0) (hq : Function.Surjective q)
    (h₂ : IsUnit (2 : R)) {a : S} {b : R} (hb : IsUnit b) (hab : a ^ 2 = q b) :
    ∃ r : R, q r = a ∧ r ^ 2 = b := by
  obtain ⟨s, hs⟩ := hq a
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (h₂.mul hb)
  let d := b - s ^ 2
  have hqd : q d = 0 := by
    rw [show d = b - s ^ 2 from rfl, map_sub, map_pow, hs, hab, sub_self]
  refine ⟨s + s * v * d, by rw [map_add, map_mul, hqd, mul_zero, add_zero, hs], ?_⟩
  have hd : d ^ 2 = 0 := hsq d hqd
  have he : d = b - s ^ 2 := rfl
  linear_combination (s * v) ^ 2 * hd - 2 * v * hd + d * hv + (1 + 2 * v * d) * he

private theorem eq_one_of_sq_eq_one (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥) {U : Y.Opens} {r : Γ(Y, U)}
    (hr : (c.app U).hom r = 1) (hsq : r ^ 2 = 1) : r = 1 := by
  have hnil : (r - 1) ^ 2 = 0 := WeilModuliSquareZeroFrames.app_sq_eq_zero c hc
    (by rw [map_sub, hr, map_one, sub_self])
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (WeilModuliSquareZeroPicardRoot.isUnit_two f U)
  linear_combination v * hsq - v * hnil - (r - 1) * hv

private theorem frame_coefficient {L : Y.Modules} {U : Y.Opens} {s t : Γ(L, U)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t U) :
    ∃ a : Γ(Y, U), IsUnit a ∧ a • s = t := by
  obtain ⟨a, ha⟩ := (hs.bijective le_rfl le_rfl).surjective t
  have hframe : IsFrameOn (a • res le_rfl s) U := by
    change a • res le_rfl s = t at ha
    rw [ha]
    exact ht
  exact ⟨a, IsFrameOn.isUnit_of_isFrameOn_smul s hs le_rfl le_rfl a hframe,
    by simpa only [GlueT2.map_refl] using ha⟩

private noncomputable abbrev reduceSquare (c : X ⟶ Y) {L : Y.Modules} {U : Y.Opens}
    (t : Γ(L ⊗ L, U)) : Γ((pullback c).obj L ⊗ (pullback c).obj L, c ⁻¹ᵁ U) :=
  (pullbackTensorObjIso c L L).hom.app (c ⁻¹ᵁ U) (pullbackLocalSection c t)

private theorem reduceSquare_smul (c : X ⟶ Y) {L : Y.Modules} {U : Y.Opens} (b : Γ(Y, U))
    (t : Γ(L ⊗ L, U)) :
    reduceSquare c (b • t) = (c.app U).hom b • reduceSquare c t := by
  rw [reduceSquare, pullbackLocalSection_smul, Hom.app_smul]

private theorem res_reduceSquare (c : X ⟶ Y) {L : Y.Modules} {U V : Y.Opens}
    (h : V ≤ U) (t : Γ(L ⊗ L, U)) :
    res (show c ⁻¹ᵁ V ≤ c ⁻¹ᵁ U from fun _ hx => h hx) (reduceSquare c t) =
      reduceSquare c (res h t) := by
  let k : c ⁻¹ᵁ V ≤ c ⁻¹ᵁ U := fun _ hx => h hx
  let e := (pullbackTensorObjIso c L L).hom
  have hn := ConcreteCategory.congr_hom (e.mapPresheaf.naturality (homOfLE k).op)
    (pullbackLocalSection c t)
  change e.app (c ⁻¹ᵁ V) (res k (pullbackLocalSection c t)) = res k (reduceSquare c t) at hn
  have hpb : res k (pullbackLocalSection c t) = pullbackLocalSection c (res h t) :=
    map_homOfLE_pullbackLocalSection c h t
  exact hn.symm.trans (congrArg (e.app (c ⁻¹ᵁ V)) hpb)

private theorem exists_normalized_square_frame (c : X ⟶ Y)
    (hu : Function.Surjective (Units.map c.appTop.hom.toMonoidHom)) {L : Y.Modules}
    (e₀ : 𝟙_ X.Modules ≅ (pullback c).obj L) (e₂ : 𝟙_ Y.Modules ≅ L ⊗ L) :
    ∃ (s : Γ((pullback c).obj L, c ⁻¹ᵁ ⊤)) (t : Γ(L ⊗ L, ⊤)),
      IsFrameOn s (c ⁻¹ᵁ ⊤) ∧ IsFrameOn t ⊤ ∧ reduceSquare c t = tensorSections s s := by
  let s := e₀.hom.app (c ⁻¹ᵁ ⊤) (unitSection (c ⁻¹ᵁ ⊤))
  let t := e₂.hom.app ⊤ (unitSection ⊤)
  have hs : IsFrameOn s (c ⁻¹ᵁ ⊤) := (isFrameOn_unitSection _).map_iso e₀
  have ht : IsFrameOn t ⊤ := (isFrameOn_unitSection _).map_iso e₂
  obtain ⟨a, ha, h⟩ := frame_coefficient
    ((ht.pullbackLocalSection c).map_iso (pullbackTensorObjIso c L L))
    (hs.tensorSections_monoidalV2 hs)
  obtain ⟨v, hv⟩ := hu ha.unit
  have hv' : (c.app ⊤).hom (v : Γ(Y, ⊤)) = a := (congrArg Units.val hv).trans ha.unit_spec
  refine ⟨s, (v : Γ(Y, ⊤)) • t, hs, GlueT2.isFrameOn_unit_smul ht _ v.isUnit, ?_⟩
  rw [reduceSquare_smul, hv']
  exact h

private theorem exists_normalized_local_frame (f : Y ⟶ Spec (CommRingCat.of ℂ))
    (c : X ⟶ Y) [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥) {L : Y.Modules} {U : Y.Opens}
    (hU : IsAffineOpen U) {p : Γ(L, U)} (hp : IsFrameOn p U)
    {s : Γ((pullback c).obj L, c ⁻¹ᵁ U)} (hs : IsFrameOn s (c ⁻¹ᵁ U))
    {t : Γ(L ⊗ L, U)} (ht : IsFrameOn t U) (hst : reduceSquare c t = tensorSections s s) :
    ∃ w : Γ(L, U), IsFrameOn w U ∧ pullbackLocalSection c w = s ∧ tensorSections w w = t := by
  obtain ⟨a, _, ha⟩ := frame_coefficient (hp.pullbackLocalSection c) hs
  obtain ⟨b, hb, hbt⟩ := frame_coefficient (hp.tensorSections_monoidalV2 hp) ht
  have hscalar := congrArg (reduceSquare c) hbt
  have hpb : reduceSquare c (tensorSections p p) =
      tensorSections (pullbackLocalSection c p) (pullbackLocalSection c p) :=
    pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2 c p p
  rw [reduceSquare_smul, hst, ← ha, tensorSections_smul_left, tensorSections_smul_right,
    smul_smul, ← pow_two, hpb] at hscalar
  have hframe := (hp.pullbackLocalSection c).tensorSections_monoidalV2 (hp.pullbackLocalSection c)
  have hab : a ^ 2 = (c.app U).hom b := by
    apply (hframe.bijective le_rfl le_rfl).1
    simpa only [GlueT2.map_refl] using hscalar.symm
  obtain ⟨r, hred, hrsq⟩ := exists_scalar_root (c.app U).hom
    (fun _ => WeilModuliSquareZeroFrames.app_sq_eq_zero c hc) (c.app_surjective U hU)
    (WeilModuliSquareZeroPicardRoot.isUnit_two f U) hb hab
  have hr : IsUnit r := isUnit_of_mul_isUnit_left (by rwa [← pow_two, hrsq])
  refine ⟨r • p, GlueT2.isFrameOn_unit_smul hp r hr, ?_, ?_⟩
  · rw [pullbackLocalSection_smul, hred, ha]
  · rw [tensorSections_smul_left, tensorSections_smul_right, smul_smul, ← pow_two, hrsq, hbt]

private theorem eq_of_normalized_frames (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥) {L : Y.Modules} {U : Y.Opens}
    {p q : Γ(L, U)} (hp : IsFrameOn p U) (hq : IsFrameOn q U)
    (hred : pullbackLocalSection c q = pullbackLocalSection c p)
    (hsq : tensorSections q q = tensorSections p p) : q = p := by
  obtain ⟨a, _, ha⟩ := frame_coefficient hp hq
  rw [← ha, pullbackLocalSection_smul] at hred
  have hred' : (c.app U).hom a = 1 := by
    apply ((hp.pullbackLocalSection c).bijective le_rfl le_rfl).1
    simpa only [GlueT2.map_refl, one_smul] using hred
  rw [← ha, tensorSections_smul_left, tensorSections_smul_right, smul_smul, ← pow_two] at hsq
  have hsq' : a ^ 2 = 1 := by
    apply ((hp.tensorSections_monoidalV2 hp).bijective le_rfl le_rfl).1
    simpa only [GlueT2.map_refl, one_smul] using hsq
  rw [eq_one_of_sq_eq_one f c hc hred' hsq', one_smul] at ha
  exact ha.symm

private theorem nonempty_iso_unit_of_square
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (hu : Function.Surjective (Units.map c.appTop.hom.toMonoidHom)) {L : Y.Modules}
    (hL : IsInvertible L) (e₀ : 𝟙_ X.Modules ≅ (pullback c).obj L)
    (e₂ : 𝟙_ Y.Modules ≅ L ⊗ L) : Nonempty (L ≅ 𝟙_ Y.Modules) := by
  obtain ⟨s, t, hs, ht, hst⟩ := exists_normalized_square_frame c hu e₀ e₂
  let preTop (U : Y.Opens) : c ⁻¹ᵁ U ≤ c ⁻¹ᵁ (⊤ : Y.Opens) := le_top
  let S (U : Y.Opens) : Set (Γ(𝟙_ Y.Modules, U) × Γ(L, U)) :=
    {p | p.1 = unitSection U ∧ IsFrameOn p.2 U ∧
      pullbackLocalSection c p.2 = res (preTop U) s ∧ tensorSections p.2 p.2 = res le_top t}
  refine (exists_iso_app_eq_of_isFrameOn_of_eq_smul S
    (fun U p hp => ⟨hp.1.symm ▸ isFrameOn_unitSection U, hp.2.1⟩) ?_ ?_ ?_).elim
    (fun e _ => ⟨e.symm⟩)
  · intro y
    obtain ⟨V, p, hy, hp⟩ := hL.exists_isFrameOn_monoidalV2 y
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset hy
    have hcompat : reduceSquare c (res (show U ≤ ⊤ from le_top) t) =
        tensorSections (res (preTop U) s) (res (preTop U) s) := by
      exact (res_reduceSquare c le_top t).symm.trans
        ((congrArg (res (preTop U)) hst).trans (map_homOfLE_tensorSections (preTop U) s s))
    obtain ⟨w, hw, hw₀, hw₂⟩ := exists_normalized_local_frame f c hc hU
      ((hp.map (homOfLE hUV)).mono hUV) ((hs.map (homOfLE (preTop U))).mono (preTop U))
      ((ht.map (homOfLE (show U ≤ ⊤ from le_top))).mono le_top) hcompat
    exact ⟨U, hyU, ⟨⟨unitSection U, w⟩, rfl, hw, hw₀, hw₂⟩⟩
  · intro U V h p hp
    refine ⟨?_, (hp.2.1.map (homOfLE h)).mono h, ?_, ?_⟩
    · change res h p.1 = unitSection V
      exact (congrArg (res h) hp.1).trans (map_unitSection (homOfLE h))
    · let k : c ⁻¹ᵁ V ≤ c ⁻¹ᵁ U := fun _ hx => h hx
      exact (map_homOfLE_pullbackLocalSection c h p.2).symm.trans
        ((congrArg (res k) hp.2.2.1).trans (res_res (preTop U) k s))
    · exact (map_homOfLE_tensorSections h p.2 p.2).symm.trans
        ((congrArg (res h) hp.2.2.2).trans (res_res le_top h t))
  · intro U p q hp hq
    have he := eq_of_normalized_frames f c hc hp.2.1 hq.2.1
      (hq.2.2.1.trans hp.2.2.1.symm) (hq.2.2.2.trans hp.2.2.2.symm)
    exact ⟨1, by rw [one_smul, hq.1, hp.1], by rw [one_smul, he]⟩

private noncomputable def tensorSquareInterchange (M D : Y.Modules) :
    (M ⊗ D) ⊗ (M ⊗ D) ≅ (M ⊗ M) ⊗ (D ⊗ D) :=
  ⟨MonoidalCategory.tensorμ M D M D, MonoidalCategory.tensorδ M D M D,
    MonoidalCategory.tensorμ_tensorδ M D M D, MonoidalCategory.tensorδ_tensorμ M D M D⟩

/-- Compare two invertible lines by trivializing their tensor quotient.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R). -/
private theorem compare_tensor_square_roots
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (hu : Function.Surjective (Units.map c.appTop.hom.toMonoidHom))
    (M M' : Y.Modules) (hM : IsInvertible M) (hM' : IsInvertible M')
    (h₀ : Nonempty ((pullback c).obj M ≅ (pullback c).obj M'))
    (hsq : Nonempty (M ⊗ M ≅ M' ⊗ M')) :
    Nonempty (M ≅ M') := by
  obtain ⟨e₀⟩ := h₀
  obtain ⟨e₂⟩ := hsq
  let D := dual M'
  let L := M ⊗ D
  obtain ⟨hD, ⟨ev⟩⟩ := hM'.dual_monoidalV2
  obtain ⟨d₀⟩ := hM'.pullback_dual_monoidalV2 c
  obtain ⟨_, ⟨ev₀⟩⟩ := (hM'.pullback c).dual_monoidalV2
  let trivial₀ : (pullback c).obj L ≅ 𝟙_ X.Modules :=
    pullbackTensorObjIso c M D ≪≫ tensorIso e₀ d₀ ≪≫ ev₀
  let trivial₂ : L ⊗ L ≅ 𝟙_ Y.Modules :=
    tensorSquareInterchange M D ≪≫ tensorIso e₂ (Iso.refl (D ⊗ D)) ≪≫
      (tensorSquareInterchange M' D).symm ≪≫ tensorIso ev ev ≪≫ λ_ (𝟙_ Y.Modules)
  obtain ⟨e⟩ := nonempty_iso_unit_of_square f c hc hu (hM.tensor_monoidalV2 hD)
    trivial₀.symm trivial₂.symm
  exact nonempty_iso_of_tensor_iso_tensorUnit (Iso.refl D) ⟨(β_ D M) ≪≫ e⟩ ⟨(β_ D M') ≪≫ ev⟩

#print axioms compare_tensor_square_roots

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardUnique
