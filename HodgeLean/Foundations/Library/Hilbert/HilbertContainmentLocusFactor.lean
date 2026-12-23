module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

/-! # General tools for the containment locus (H-hilb unit U9)

Factorisation through a closed immersion read on kernels (`factor_iff_ker_le`,
`factor_iff_comap_ker_eq_bot`), the quotient test maps `quotientTestMap` and their kernels, and the
gluing of ideal sheaves along open immersions used by the bodies in `HilbertContainmentLocusProofs`.
This module imports no proof, so the checks that use only these tools stay in a closure with
no proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocusProofs

/-- A morphism `g : Y ⟶ A` factors through a closed immersion `i : X ⟶ A` exactly when the ideal
of `i` lies in the kernel of `g`.
Source: Mathlib, `AlgebraicGeometry.IsClosedImmersion.lift` and
`AlgebraicGeometry.Scheme.Hom.le_ker_comp`. -/
theorem factor_iff_ker_le {Y X A : Scheme.{0}} (i : X ⟶ A) [IsClosedImmersion i] (g : Y ⟶ A) :
    (∃ c : Y ⟶ X, c ≫ i = g) ↔ i.ker ≤ g.ker := by
  constructor
  · rintro ⟨c, rfl⟩
    exact c.le_ker_comp i
  · intro hle
    exact ⟨IsClosedImmersion.lift i g hle, IsClosedImmersion.lift_fac i g hle⟩

/-- A morphism `g : Y ⟶ A` factors through a closed immersion `i : X ⟶ A` exactly when the
pullback of the ideal of `i` along `g` is the zero ideal of `Y`.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData.le_map_iff_comap_le` and
`AlgebraicGeometry.Scheme.IdealSheafData.map_bot`. -/
theorem factor_iff_comap_ker_eq_bot {Y X A : Scheme.{0}} (i : X ⟶ A) [IsClosedImmersion i]
    (g : Y ⟶ A) : (∃ c : Y ⟶ X, c ≫ i = g) ↔ i.ker.comap g = ⊥ := by
  rw [factor_iff_ker_le i g, eq_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.map_bot]

/-- If `t : T ⟶ H` maps `T` into an open `V ≤ U`, the kernel of `t` on sections over `U` is the
preimage, under restriction to `V`, of its kernel on sections over `V`.
Source: Mathlib, `AlgebraicGeometry.Scheme.Hom.naturality`. -/
theorem ker_app_eq_comap_of_preimage_eq_top {T H : Scheme.{0}} (t : T ⟶ H) {U V : H.Opens}
    (hVU : V ≤ U) (hV : t ⁻¹ᵁ V = ⊤) :
    RingHom.ker (t.app U).hom =
      (RingHom.ker (t.app V).hom).comap (H.presheaf.map (homOfLE hVU).op).hom := by
  have hUV : t ⁻¹ᵁ V = t ⁻¹ᵁ U := le_antisymm (t.preimage_mono hVU) (hV ▸ le_top)
  have hnat := t.naturality (homOfLE hVU).op
  have hm : T.presheaf.map ((TopologicalSpace.Opens.map t.base).map (homOfLE hVU).op.unop).op =
      T.presheaf.map (eqToHom hUV).op := rfl
  rw [hm] at hnat
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap]
  have hx := congrArg (fun φ => φ.hom x) hnat
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hx
  rw [hx]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).symm

/-- Restricting a test map `t : T ⟶ H` to the open `t ⁻¹ᵁ U` does not change its kernel on
sections over `U`.
Source: Mathlib, `AlgebraicGeometry.Scheme.Opens.ι_app_self`. -/
theorem ker_app_restrict_preimage {T H : Scheme.{0}} (t : T ⟶ H) (U : H.Opens) :
    RingHom.ker (((t ⁻¹ᵁ U).ι ≫ t).app U).hom = RingHom.ker (t.app U).hom := by
  change RingHom.ker (((t ⁻¹ᵁ U).ι.app (t ⁻¹ᵁ U)).hom.comp (t.app U).hom) = _
  refine RingHom.ker_comp_of_injective _ ?_
  have key : ∀ {A B : CommRingCat.{0}} (e : A = B), Function.Injective (eqToHom e).hom := by
    rintro A B rfl
    simpa using Function.injective_id
  rw [Scheme.Opens.ι_app_self, eqToHom_op, eqToHom_map]
  exact key _

/-- The restriction of a test map to `t ⁻¹ᵁ U` maps into `U`. -/
theorem restrict_preimage_preimage_eq_top {T H : Scheme.{0}} (t : T ⟶ H) (U : H.Opens) :
    ((t ⁻¹ᵁ U).ι ≫ t) ⁻¹ᵁ U = ⊤ := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]

/-- The test map `Spec (Γ(H, V) ⧸ J) ⟶ H` of the closed subscheme of an affine open `V` cut out
by an ideal `J`.
Source: Mathlib, `AlgebraicGeometry.IsAffineOpen.fromSpec` and `AlgebraicGeometry.Spec.map`. -/
def quotientTestMap {H : Scheme.{0}} (V : H.affineOpens) (J : Ideal Γ(H, V)) :
    Spec (CommRingCat.of (Γ(H, V) ⧸ J)) ⟶ H :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ V.2.fromSpec

theorem quotientTestMap_preimage {H : Scheme.{0}} (V : H.affineOpens) (J : Ideal Γ(H, V)) :
    quotientTestMap V J ⁻¹ᵁ V.1 = ⊤ := by
  rw [quotientTestMap, Scheme.Hom.comp_preimage, V.2.fromSpec_preimage_self,
    Scheme.Hom.preimage_top]

/-- The sections of `quotientTestMap V J` over `V` are the quotient map, up to isomorphisms. -/
theorem quotientTestMap_app {H : Scheme.{0}} (V : H.affineOpens) (J : Ideal Γ(H, V)) :
    (quotientTestMap V J).app V.1 = CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
      (Scheme.ΓSpecIso _).inv ≫
        (Spec (CommRingCat.of (Γ(H, V) ⧸ J))).presheaf.map
          (eqToHom (quotientTestMap_preimage V J)).op := by
  show (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ V.2.fromSpec).app V.1 = _
  rw [Scheme.Hom.comp_app, V.2.fromSpec_app_self, Category.assoc,
    Scheme.Hom.naturality]
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

/-- The kernel of `quotientTestMap V J` on sections over `V` is `J`. -/
theorem ker_quotientTestMap_app {H : Scheme.{0}} (V : H.affineOpens) (J : Ideal Γ(H, V)) :
    RingHom.ker ((quotientTestMap V J).app V.1).hom = J := by
  rw [quotientTestMap_app, CommRingCat.hom_comp, RingHom.ker_comp_of_injective]
  · exact Ideal.mk_ker
  · exact (ConcreteCategory.bijective_of_isIso _).1

/-- Gluing: a property `Q` of test maps into `H` that restricts to opens, is local on the source,
and on every affine open `U` is cut out by an ideal of `Γ(H, U)` (for test maps into `U`), is
represented by a closed subscheme of `H`.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData` (an ideal sheaf is a family of ideals on
affine opens compatible with basic opens) and `AlgebraicGeometry.Scheme.Hom.ker`. -/
theorem idealSheafData_of_affineLocal {H : Scheme.{0}} (Q : ∀ T : Scheme.{0}, (T ⟶ H) → Prop)
    (hres : ∀ (T : Scheme.{0}) (t : T ⟶ H) (W : T.Opens), Q T t → Q W.toScheme (W.ι ≫ t))
    (hglue : ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∀ x : T, ∃ W : T.Opens, x ∈ W ∧ Q W.toScheme (W.ι ≫ t)) → Q T t)
    (hloc : ∀ U : H.affineOpens, ∃ I : Ideal Γ(H, U), ∀ (T : Scheme.{0}) (t : T ⟶ H),
      t ⁻¹ᵁ U.1 = ⊤ → (I ≤ RingHom.ker (t.app U.1).hom ↔ Q T t)) :
    ∃ L : H.IdealSheafData, ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔ Q T t := by
  choose I hI using hloc
  have hcompat : ∀ (U V : H.affineOpens) (hVU : V.1 ≤ U.1),
      (I U).map (H.presheaf.map (homOfLE hVU).op).hom = I V := by
    intro U V hVU
    have key : ∀ J : Ideal Γ(H, V),
        (I U).map (H.presheaf.map (homOfLE hVU).op).hom ≤ J ↔ I V ≤ J := by
      intro J
      have hV := quotientTestMap_preimage V J
      have hU : quotientTestMap V J ⁻¹ᵁ U.1 = ⊤ :=
        top_le_iff.mp (le_trans hV.ge ((quotientTestMap V J).preimage_mono hVU))
      rw [Ideal.map_le_iff_le_comap]
      conv_lhs => rw [← ker_quotientTestMap_app V J,
        ← ker_app_eq_comap_of_preimage_eq_top _ hVU hV]
      conv_rhs => rw [← ker_quotientTestMap_app V J]
      exact (hI U _ _ hU).trans (hI V _ _ hV).symm
    exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)
  let L : H.IdealSheafData :=
    { ideal := I
      map_ideal_basicOpen := fun U f => hcompat U (H.affineBasicOpen f) (H.basicOpen_le f) }
  refine ⟨L, fun T t => ?_⟩
  rw [factor_iff_ker_le, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker,
    Scheme.IdealSheafData.le_ofIdeals_iff]
  constructor
  · intro hle
    apply hglue
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      H.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (t x)) isOpen_univ
    refine ⟨t ⁻¹ᵁ U, hxU, ?_⟩
    refine (hI ⟨U, hU⟩ _ _ (restrict_preimage_preimage_eq_top t U)).mp ?_
    rw [ker_app_restrict_preimage]
    exact hle ⟨U, hU⟩
  · intro hQ U
    have h1 := (hI U _ _ (restrict_preimage_preimage_eq_top t U.1)).mpr
      (hres T t (t ⁻¹ᵁ U.1) hQ)
    rw [ker_app_restrict_preimage] at h1
    exact h1

/-- An ideal sheaf whose pullback along an iso is zero is zero. -/
theorem comap_hom_eq_bot_iff {X Y : Scheme.{0}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊥ ↔ J = ⊥ := by
  constructor
  · intro hJ
    rw [← Scheme.IdealSheafData.comap_id J, ← e.inv_hom_id, Scheme.IdealSheafData.comap_comp,
      hJ, Scheme.IdealSheafData.comap_bot _]
  · rintro rfl
    exact Scheme.IdealSheafData.comap_bot _

/-- Restricting the test map to an open `W ⊆ T` pulls the ideal back along the open immersion
`Z_W ⟶ Z_T`.
Source: Mathlib, `CategoryTheory.Limits.pullbackLeftPullbackSndIso`. -/
theorem comap_fst_restrict_iff {Y H T : Scheme.{0}} (f : Y ⟶ H) (K : Y.IdealSheafData)
    (t : T ⟶ H) (W : T.Opens) :
    K.comap (pullback.fst f (W.ι ≫ t)) = ⊥ ↔
      (K.comap (pullback.fst f t)).comap (pullback.fst (pullback.snd f t) W.ι) = ⊥ := by
  rw [← Scheme.IdealSheafData.comap_comp, ← pullbackLeftPullbackSndIso_hom_fst f t W.ι,
    Scheme.IdealSheafData.comap_comp]
  exact (comap_hom_eq_bot_iff _ _).symm

/-- An ideal sheaf that pulls back to zero along a jointly surjective family of open immersions is
zero.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData.le_of_iSup_eq_top` and
`AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion`. -/
theorem eq_bot_of_comap_openImmersions {P : Scheme.{0}} (J : P.IdealSheafData) {ι : Type}
    (X : ι → Scheme.{0}) (g : ∀ i, X i ⟶ P) [∀ i, IsOpenImmersion (g i)]
    (hcov : ∀ y : P, ∃ i, y ∈ Set.range (g i)) (hJ : ∀ i, J.comap (g i) = ⊥) : J = ⊥ := by
  refine le_bot_iff.mp (Scheme.IdealSheafData.le_of_iSup_eq_top
    (ι := {W : P.affineOpens // ∃ i, W.1 ≤ (g i).opensRange}) (fun W => W.1) ?_ ?_)
  · rw [eq_top_iff]
    intro y _
    obtain ⟨i, hi⟩ := hcov y
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWle⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open (a := y) hi (g i).opensRange.2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, i, hWle⟩, hyW⟩
  · rintro ⟨W, i, hWi⟩
    have hW' : IsAffineOpen ((g i) ⁻¹ᵁ W.1) := W.2.preimage_of_isOpenImmersion (g i) hWi
    have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J (g i) ⟨_, hW'⟩
    rw [hJ i] at h1
    have hsurj : Function.Surjective ((g i).appIso ((g i) ⁻¹ᵁ W.1)).inv.hom :=
      (ConcreteCategory.bijective_of_isIso _).2
    have h2 : J.ideal ⟨(g i) ''ᵁ ((g i) ⁻¹ᵁ W.1), hW'.image_of_isOpenImmersion (g i)⟩ = ⊥ := by
      rw [← Ideal.map_comap_of_surjective _ hsurj
        (J.ideal ⟨(g i) ''ᵁ ((g i) ⁻¹ᵁ W.1), hW'.image_of_isOpenImmersion (g i)⟩), ← h1]
      exact Ideal.map_bot
    have h3 : (⟨(g i) ''ᵁ ((g i) ⁻¹ᵁ W.1), hW'.image_of_isOpenImmersion (g i)⟩ :
        P.affineOpens) = W :=
      Subtype.ext (by
        show (g i) ''ᵁ ((g i) ⁻¹ᵁ W.1) = W.1
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hWi])
    rw [h3] at h2
    simp only [h2, le_refl, bot_le]

end HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocusProofs
