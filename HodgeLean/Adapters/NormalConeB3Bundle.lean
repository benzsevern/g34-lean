module

public import HodgeLean.Adapters.NormalConeB3Embed
public import HodgeLean.Adapters.NormalConeB3Comap

@[expose] public section

/-! # Diagonal cone coefficient: sections of the normal bundle over a chart

Over an affine open `W` of `X`, the sections of the normal bundle over any open equal to the
preimage of `W` are the conormal algebra `Sym(I(W)/I(W)²)`, through the chart. This
identification sends the pulled-back functions of `W` to scalars and is compatible with
restriction to a smaller affine open.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

/-- A composite with `CommRingCat.ofHom c`, applied.
Source: Mathlib, `CommRingCat.comp_apply`. -/
theorem a3b3_comp_ofHom_apply {A B : CommRingCat.{u}} {C : Type u} [CommRing C] (f : A ⟶ B)
    (c : B →+* C) (x : A) : (f ≫ CommRingCat.ofHom c) x = c (f x) := rfl

section chart
variable {X : Scheme.{u}} {I : X.IdealSheafData} (H : (a3b3_normalDiagramMap X I).Coequifibered)

/-- The chart over `W` lands in every open equal to the preimage of `W`.
Source: theorem `a3b3_normalChart_range`. -/
theorem a3b3_chart_le (W : X.affineOpens) (O : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O) :
    (⊤ : (Spec (CommRingCat.of (a3b3_conormalAlg (I.ideal W)))).Opens) ≤
      a3b3_normalChart X I H W ⁻¹ᵁ O := by
  intro x _
  change a3b3_normalChart X I H W x ∈ O
  rw [← hO]
  have : a3b3_normalChart X I H W x ∈ Set.range (a3b3_normalBundleProj X I H ⁻¹ᵁ W.1).ι :=
    (a3b3_normalChart_range H W) ▸ ⟨x, rfl⟩
  rwa [Scheme.Opens.range_ι] at this

/-- The sections of the normal bundle over an open equal to the preimage of an affine `W`, read in
the chart over `W`.
Source: Mathlib, `AlgebraicGeometry.Scheme.Hom.appLE` and `Scheme.ΓSpecIso`. -/
def a3b3_chartSec (W : X.affineOpens) (O : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O) :
    Γ(a3b3_normalBundle X I H, O) →+* a3b3_conormalAlg (I.ideal W) :=
  ((a3b3_normalChart X I H W).appLE O ⊤ (a3b3_chart_le H W O hO) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (a3b3_conormalAlg (I.ideal W)))).hom).hom

/-- The chart identifies the sections over the preimage of `W` with the conormal algebra.
Source: Mathlib, `Scheme.Hom.appIso_hom'`. -/
theorem a3b3_chartSec_bijective (W : X.affineOpens) (O : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O) :
    Function.Bijective (a3b3_chartSec H W O hO) := by
  have hrange : a3b3_normalChart X I H W ''ᵁ ⊤ = O := by
    rw [Scheme.Hom.image_top_eq_opensRange, ← hO]
    ext x
    change x ∈ Set.range (a3b3_normalChart X I H W) ↔ _
    rw [a3b3_normalChart_range H W, Scheme.Opens.range_ι]
  subst hrange
  have e : (a3b3_normalChart X I H W).appLE (a3b3_normalChart X I H W ''ᵁ ⊤) ⊤
      (a3b3_chart_le H W _ hO) = ((a3b3_normalChart X I H W).appIso ⊤).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  unfold a3b3_chartSec
  rw [e]
  exact ConcreteCategory.bijective_of_isIso _

/-- The chart sends pulled-back functions of `W` to scalars.
Source: theorems `a3b3_normalChart_proj` and `a3b3_fromSpec_appLE_apply`. -/
theorem a3b3_chartSec_proj (W : X.affineOpens) (O : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O) (h : O ≤ a3b3_normalBundleProj X I H ⁻¹ᵁ W.1)
    (b : Γ(X, W.1)) :
    a3b3_chartSec H W O hO ((a3b3_normalBundleProj X I H).appLE W.1 O h b) =
      algebraMap Γ(X, W.1) _ b := by
  unfold a3b3_chartSec
  rw [← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  simp only [a3b3_normalChart_proj]
  have h1 : (⊤ : (Spec Γ(X, W.1)).Opens) ≤ W.2.fromSpec ⁻¹ᵁ W.1 :=
    W.2.fromSpec_preimage_self.ge
  have h2 : (⊤ : (Spec (CommRingCat.of (a3b3_conormalAlg (I.ideal W)))).Opens) ≤
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.1) (a3b3_conormalAlg (I.ideal W)))) ⁻¹ᵁ ⊤ :=
    fun _ _ => trivial
  rw [← Scheme.Hom.appLE_comp_appLE _ _ W.1 ⊤ ⊤ h1 h2, Category.assoc, CommRingCat.comp_apply,
    a3b3_fromSpec_appLE_apply W.2]
  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.1)
      (a3b3_conormalAlg (I.ideal W))))).appLE ⊤ ⊤ h2 =
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.1) (a3b3_conormalAlg (I.ideal W))))).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [h3, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  exact congrArg (algebraMap Γ(X, W.1) (a3b3_conormalAlg (I.ideal W)))
    (Iso.inv_hom_id_apply (C := CommRingCat) (Scheme.ΓSpecIso Γ(X, W.1)) b)

/-- Sections read in two charts related by a ring map `c` of conormal algebras.
Source: Mathlib, `Scheme.Hom.appLE_comp_appLE` and `Scheme.ΓSpecIso_naturality`. -/
theorem a3b3_chartSec_of_eq {W U : X.affineOpens}
    (c : a3b3_conormalAlg (I.ideal U) →+* a3b3_conormalAlg (I.ideal W))
    (hc : a3b3_normalChart X I H W = Spec.map (CommRingCat.ofHom c) ≫ a3b3_normalChart X I H U)
    (O O' : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ U.1 = O) (hO' : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O')
    (hle : O' ≤ O) (x : Γ(a3b3_normalBundle X I H, O)) :
    a3b3_chartSec H W O' hO' ((a3b3_normalBundle X I H).presheaf.map (homOfLE hle).op x) =
      c (a3b3_chartSec H U O hO x) := by
  unfold a3b3_chartSec
  rw [← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]
  simp only [hc]
  have h2 : (⊤ : (Spec (CommRingCat.of (a3b3_conormalAlg (I.ideal W)))).Opens) ≤
      Spec.map (CommRingCat.ofHom c) ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom c))
    (a3b3_normalChart X I H U) O ⊤ ⊤ (a3b3_chart_le H U O hO) h2
  rw [← this]
  have h3 : (Spec.map (CommRingCat.ofHom c)).appLE ⊤ ⊤ h2 =
      (Spec.map (CommRingCat.ofHom c)).appTop :=
    Scheme.Hom.appLE_eq_app _
  simp only [h3, Category.assoc, Scheme.ΓSpecIso_naturality]
  simp only [← Category.assoc]
  exact a3b3_comp_ofHom_apply (B := CommRingCat.of (a3b3_conormalAlg (I.ideal U))) _ c x

/-- The chart is compatible with restriction to a basic open of the affine open.
Source: theorem `a3b3_glueChart_restrict`. -/
theorem a3b3_chartSec_restrict {W U : X.affineOpens} (f : a3b2_site W ⟶ a3b2_site U)
    (O O' : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ U.1 = O) (hO' : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O')
    (hle : O' ≤ O) (x : Γ(a3b3_normalBundle X I H, O)) :
    a3b3_chartSec H W O' hO' ((a3b3_normalBundle X I H).presheaf.map (homOfLE hle).op x) =
      a3b3_conormalMap (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from
        Scheme.AffineZariskiSite.toOpens_mono f.le)).op).hom (I.ideal U)
        (I.ideal W) (a3b3_res_ideal_le I (Scheme.AffineZariskiSite.toOpens_mono f.le))
        (a3b3_chartSec H U O hO x) :=
  a3b3_chartSec_of_eq H _ (a3b3_glueChart_restrict H f) O O' hO hO' hle x

/-- The chart is compatible with restriction to any smaller affine open: both sides agree over
every common basic open, and sections of the normal bundle are determined locally.
Source: theorems `a3b3_chartSec_restrict` and `a3b3_conormalMap_comp`; Mathlib,
`TopCat.Sheaf.eq_of_locally_eq'` and `exists_basicOpen_le_affine_inter`. -/
theorem a3b3_chartSec_res {W U : X.affineOpens} (h : W ≤ U)
    (O O' : (a3b3_normalBundle X I H).Opens)
    (hO : a3b3_normalBundleProj X I H ⁻¹ᵁ U.1 = O) (hO' : a3b3_normalBundleProj X I H ⁻¹ᵁ W.1 = O')
    (hle : O' ≤ O) (x : Γ(a3b3_normalBundle X I H, O)) :
    a3b3_chartSec H W O' hO' ((a3b3_normalBundle X I H).presheaf.map (homOfLE hle).op x) =
      a3b3_conormalMap (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom (I.ideal U)
        (I.ideal W) (a3b3_res_ideal_le I h) (a3b3_chartSec H U O hO x) := by
  obtain ⟨y, hy⟩ := (a3b3_chartSec_bijective H W O' hO').2
    (a3b3_conormalMap (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom (I.ideal U)
        (I.ideal W) (a3b3_res_ideal_le I h) (a3b3_chartSec H U O hO x))
  rw [← hy]
  congr 1
  let S := {Z : X.affineOpens // a3b2_site Z ≤ a3b2_site W ∧ a3b2_site Z ≤ a3b2_site U}
  have hZW : ∀ Z : S, a3b3_normalBundleProj X I H ⁻¹ᵁ Z.1.1 ≤ O' := fun Z => hO' ▸ (a3b3_normalBundleProj X I H).preimage_mono
    (Scheme.AffineZariskiSite.toOpens_mono Z.2.1)
  refine (a3b3_normalBundle X I H).sheaf.eq_of_locally_eq' (fun Z : S => a3b3_normalBundleProj X I H ⁻¹ᵁ Z.1.1) O' (fun Z => homOfLE (hZW Z))
    ?_ _ _ fun Z => ?_
  · intro ξ hξ
    have hξW : a3b3_normalBundleProj X I H ξ ∈ W.1 := by rw [← hO'] at hξ; exact hξ
    obtain ⟨f, g, e, hx⟩ := exists_basicOpen_le_affine_inter W.2 U.2 (a3b3_normalBundleProj X I H ξ) ⟨hξW, h hξW⟩
    let Z : X.affineOpens := ⟨X.basicOpen f, W.2.basicOpen f⟩
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨Z, ⟨f, rfl⟩, ⟨g, e.symm⟩⟩, hx⟩
  · have fW : a3b2_site Z.1 ⟶ a3b2_site W := homOfLE Z.2.1
    have fU : a3b2_site Z.1 ⟶ a3b2_site U := homOfLE Z.2.2
    apply (a3b3_chartSec_bijective H Z.1 (a3b3_normalBundleProj X I H ⁻¹ᵁ Z.1.1) rfl).1
    change a3b3_chartSec H Z.1 (a3b3_normalBundleProj X I H ⁻¹ᵁ Z.1.1) rfl ((a3b3_normalBundle X I H).presheaf.map (homOfLE (hZW Z)).op
      ((a3b3_normalBundle X I H).presheaf.map (homOfLE hle).op x)) =
      a3b3_chartSec H Z.1 (a3b3_normalBundleProj X I H ⁻¹ᵁ Z.1.1) rfl ((a3b3_normalBundle X I H).presheaf.map (homOfLE (hZW Z)).op y)
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rw [show (homOfLE hle).op ≫ (homOfLE (hZW Z)).op = (homOfLE ((hZW Z).trans hle)).op from rfl,
      a3b3_chartSec_restrict H fU O _ hO rfl, a3b3_chartSec_restrict H fW O' _ hO' rfl, hy]
    have hZW' : Z.1.1 ≤ W.1 := Scheme.AffineZariskiSite.toOpens_mono fW.le
    have h3 : (I.ideal U).map ((X.presheaf.map (homOfLE hZW').op).hom.comp
        (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom) ≤ I.ideal Z.1 := by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono (a3b3_res_ideal_le I h)).trans (a3b3_res_ideal_le I hZW')
    have hc := a3b3_conormalMap_comp (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom
      (X.presheaf.map (homOfLE hZW').op).hom (I.ideal U) (I.ideal W) (I.ideal Z.1)
      (a3b3_res_ideal_le I h) (a3b3_res_ideal_le I hZW') h3
    refine RingHom.congr_fun ((a3b3_conormalMap_congr ?_ _ _ _ h3).trans hc.symm) _
    rw [← CommRingCat.hom_comp, ← Functor.map_comp]
    rfl

end chart

section vb
variable {E S : Scheme.{u}} (q : E ⟶ S)

/-- A ring isomorphism `Γ(S, V)[x₁, …, x_r] ≃ Γ(E, q⁻¹ V)` over `q`, with `q⁻¹ V` affine, makes the
coordinate morphism of `q⁻¹ V` an isomorphism.
Source: Mathlib, `IsAffineOpen.isoSpec` and `RingEquiv.toCommRingCatIso`. -/
theorem a3b3_isIso_chart_of_equiv (V : S.Opens) (hO : IsAffineOpen (q ⁻¹ᵁ V)) {r : ℕ}
    (Ψ : MvPolynomial (Fin r) Γ(S, V) ≃+* Γ(E, q ⁻¹ᵁ V))
    (hΨ : ∀ a, Ψ (MvPolynomial.C a) = q.app V a) :
    IsIso ((q ⁻¹ᵁ V).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (q.app V).hom (fun m => Ψ (MvPolynomial.X m))))) := by
  have e : MvPolynomial.eval₂Hom (q.app V).hom (fun m => Ψ (MvPolynomial.X m)) = Ψ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hΨ]
    · intro m
      simp
  rw [e]
  have : IsIso (q ⁻¹ᵁ V).toSpecΓ := inferInstanceAs (IsIso hO.isoSpec.hom)
  have : IsIso (CommRingCat.ofHom Ψ.toRingHom) := inferInstanceAs (IsIso Ψ.toCommRingCatIso.hom)
  infer_instance

/-- A vector bundle from polynomial charts: affine opens covering `S` whose preimages are affine,
with ring isomorphisms `Γ(S, U i)[x₁, …, x_r] ≃ Γ(E, q⁻¹ (U i))` over `q`, whose coordinates
transform linearly on overlaps.
Source: Hartshorne, *Algebraic Geometry*, II, Exercise 5.18; definition `a3b3_IsVectorBundle`. -/
theorem a3b3_isVectorBundle_of (r : ℕ) {ι : Type u} (U : ι → S.affineOpens)
    (hcov : ∀ s, ∃ i, s ∈ (U i).1) (haff : ∀ i, IsAffineOpen (q ⁻¹ᵁ (U i).1))
    (Ψ : ∀ i, MvPolynomial (Fin r) Γ(S, (U i).1) ≃+* Γ(E, q ⁻¹ᵁ (U i).1))
    (hΨ : ∀ i a, Ψ i (MvPolynomial.C a) = q.app (U i).1 a)
    (htr : ∀ i j, ∃ a : Fin r → Fin r → Γ(S, (U i).1 ⊓ (U j).1), ∀ m : Fin r,
      E.presheaf.map (homOfLE (q.preimage_mono inf_le_right)).op (Ψ j (MvPolynomial.X m)) =
        ∑ l : Fin r, q.app ((U i).1 ⊓ (U j).1) (a m l) *
          E.presheaf.map (homOfLE (q.preimage_mono inf_le_left)).op (Ψ i (MvPolynomial.X l))) :
    a3b3_IsVectorBundle q r :=
  ⟨ι, U, fun i m => Ψ i (MvPolynomial.X m), hcov,
    fun i => a3b3_isIso_chart_of_equiv q _ (haff i) (Ψ i) (hΨ i), htr⟩

/-- A vector bundle is flat: over each chart it is the projection of affine space.
Source: Hartshorne, *Algebraic Geometry*, III, Proposition 9.2; Mathlib,
`IsZariskiLocalAtTarget.of_iSup_eq_top` and `HasRingHomProperty.Spec_iff`. -/
theorem a3b3_flat_of_isVectorBundle {r : ℕ} (h : a3b3_IsVectorBundle q r) : Flat q := by
  obtain ⟨ι, U, t, hcov, hiso, -⟩ := h
  have hsup : ⨆ i, (U i).1 = ⊤ := eq_top_iff.2 fun s _ => by
    obtain ⟨i, hi⟩ := hcov s
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  have : IsZariskiLocalAtTarget @AlgebraicGeometry.Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.Flat.{u}) _ hsup fun i => ?_
  have := hiso i
  have hT : IsIso (U i).1.toSpecΓ := inferInstanceAs (IsIso (U i).2.isoSpec.hom)
  have e : q ∣_ (U i).1 = ((q ⁻¹ᵁ (U i).1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (q.app (U i).1).hom (t i)))) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(S, (U i).1) →+*
          MvPolynomial (Fin r) Γ(S, (U i).1))) ≫ inv (U i).1.toSpecΓ := by
    rw [← Category.assoc, IsIso.eq_comp_inv, ← Scheme.Opens.toSpecΓ_naturality, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    ext a
    simp
  rw [e]
  have : Flat (Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(S, (U i).1) →+*
      MvPolynomial (Fin r) Γ(S, (U i).1)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  infer_instance

end vb

end HodgeLean.Adapters
