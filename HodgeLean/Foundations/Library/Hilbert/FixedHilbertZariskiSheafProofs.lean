module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertRepresentationDefs
public import HodgeLean.Foundations.Library.IdealSheaf.OpenCoverGlue
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # Proofs for the Zariski sheaf property of the fixed Hilbert presheaf

Implication from gluing of ideal sheaves along open covers
(`idealSheafData_eq_of_comap_openCover`, `idealSheafData_exists_comap_openCover`) and the
locality on the base of flatness, local finite presentation, quasi-compactness,
quasi-separatedness and the geometric-fibre polynomial condition.

Route: a covering sieve of `T` contains the arrows of an open cover `𝒰` of `T.left`; its base
change `productCover X T 𝒰` is an open cover of `X × T`. The members of a compatible family on
the cover arrows agree on the overlaps (`comap_fst_eq_comap_snd`), so they glue to one ideal; the
four morphism properties are local on `T.left` (`prop_of_isPullback_openCover` with
`ideal_parameter_square`), and every geometric point of `T` factors through a member of `𝒰`.
Any other arrow of the sieve is compared on the pulled-back cover of its source.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback
  ideal_pullback_comp ideal_parameter_square)

namespace HodgeLean.Foundations.Library.Hilbert

namespace FixedHilbertZariskiSheafProofs

/-- The member `𝒰.f i` of an open cover of `T.left`, as an object over `Spec ℂ`. -/
abbrev coverObj (T : Over (Spec ↧ℂ)) (𝒰 : T.left.OpenCover) (i : 𝒰.I₀) : Over (Spec ↧ℂ) :=
  Over.mk (𝒰.f i ≫ T.hom)

/-- The member `𝒰.f i` of an open cover of `T.left`, as an arrow over `Spec ℂ`. -/
abbrev coverArrow (T : Over (Spec ↧ℂ)) (𝒰 : T.left.OpenCover) (i : 𝒰.I₀) :
    coverObj T 𝒰 i ⟶ T :=
  Over.homMk (𝒰.f i)

@[reassoc]
theorem productMap_fst (X : Over (Spec ↧ℂ)) {A B : Over (Spec ↧ℂ)} (f : A ⟶ B) :
    productMap X f ≫ pullback.fst X.hom B.hom = pullback.fst X.hom A.hom := by
  simp [productMap]

@[reassoc]
theorem productMap_snd (X : Over (Spec ↧ℂ)) {A B : Over (Spec ↧ℂ)} (f : A ⟶ B) :
    productMap X f ≫ pullback.snd X.hom B.hom = pullback.snd X.hom A.hom ≫ f.left := by
  simp [productMap]

/-- The base change to `X × T` of an open cover of `T.left`, an open cover of `X × T`. -/
def productCover (X T : Over (Spec ↧ℂ)) (𝒰 : T.left.OpenCover) : (Product X T).OpenCover :=
  Scheme.Cover.mkOfCovers 𝒰.I₀ (fun i => Product X (coverObj T 𝒰 i))
    (fun i => productMap X (coverArrow T 𝒰 i))
    (fun x => by
      have h := productMap_isPullback X (coverArrow T 𝒰 (𝒰.idx (pullback.snd X.hom T.hom x)))
      have hx : x ∈ Set.range (pullback.fst (pullback.snd X.hom T.hom)
          (coverArrow T 𝒰 (𝒰.idx (pullback.snd X.hom T.hom x))).left) := by
        rw [Scheme.Pullback.range_fst]
        exact 𝒰.covers (pullback.snd X.hom T.hom x)
      obtain ⟨w, hw⟩ := hx
      refine ⟨_, h.isoPullback.inv w, ?_⟩
      rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]
      exact hw)
    (fun i => MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (productMap_isPullback X (coverArrow T 𝒰 i)).flip
      (inferInstanceAs (IsOpenImmersion (𝒰.f i))))

/-- The pullback of an open cover of `T` along `g : Y ⟶ T`, an open cover of `Y`. -/
def pullbackOpenCover {Y T : Scheme.{0}} (𝒰 : T.OpenCover) (g : Y ⟶ T) : Y.OpenCover :=
  Scheme.Cover.mkOfCovers 𝒰.I₀ (fun i => pullback g (𝒰.f i)) (fun i => pullback.fst g (𝒰.f i))
    (fun y => by
      have hy : y ∈ Set.range (pullback.fst g (𝒰.f (𝒰.idx (g y)))) := by
        rw [Scheme.Pullback.range_fst]
        exact 𝒰.covers (g y)
      obtain ⟨w, hw⟩ := hy
      exact ⟨_, w, hw⟩)

/-- A morphism property local on the target holds for `p` once it holds for the base changes
of `p` to the members of an open cover, given by pullback squares. -/
theorem prop_of_isPullback_openCover {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtTarget P]
    {Y Z : Scheme.{0}} (p : Y ⟶ Z) (𝒰 : Z.OpenCover) {W : 𝒰.I₀ → Scheme.{0}}
    (a : ∀ i, W i ⟶ Y) (q : ∀ i, W i ⟶ 𝒰.X i) (h : ∀ i, IsPullback (a i) (q i) p (𝒰.f i))
    (hq : ∀ i, P (q i)) : P p := by
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => ?_
  have e : pullback.snd p (𝒰.f i) = (h i).isoPullback.inv ≫ q i :=
    ((h i).isoPullback_inv_snd).symm
  have hp : P (pullback.snd p (𝒰.f i)) := by
    rw [e]
    exact (MorphismProperty.cancel_left_of_respectsIso P _ _).mpr (hq i)
  exact hp

/-- Ideals on the members of `productCover X T 𝒰` whose pullbacks agree along every commuting
pair of arrows over `Spec ℂ` agree on the fibre products of the members. -/
theorem comap_fst_eq_comap_snd (X T : Over (Spec ↧ℂ)) (𝒰 : T.left.OpenCover) (i j : 𝒰.I₀)
    (A : (Product X (coverObj T 𝒰 i)).IdealSheafData)
    (B : (Product X (coverObj T 𝒰 j)).IdealSheafData)
    (h : ∀ (Z : Over (Spec ↧ℂ)) (g₁ : Z ⟶ coverObj T 𝒰 i) (g₂ : Z ⟶ coverObj T 𝒰 j),
      g₁ ≫ coverArrow T 𝒰 i = g₂ ≫ coverArrow T 𝒰 j →
        A.comap (productMap X g₁) = B.comap (productMap X g₂)) :
    A.comap (pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j))) =
      B.comap (pullback.snd (productMap X (coverArrow T 𝒰 i))
        (productMap X (coverArrow T 𝒰 j))) := by
  have hsq : pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.snd X.hom (coverObj T 𝒰 i).hom ≫ 𝒰.f i =
      pullback.snd (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.snd X.hom (coverObj T 𝒰 j).hom ≫ 𝒰.f j := by
    have ei := productMap_snd X (coverArrow T 𝒰 i)
    have ej := productMap_snd X (coverArrow T 𝒰 j)
    simp only [coverArrow, Over.homMk_left] at ei ej
    rw [← ei, ← ej, pullback.condition_assoc]
  have hfst : pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.fst X.hom (coverObj T 𝒰 i).hom =
      pullback.snd (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.fst X.hom (coverObj T 𝒰 j).hom := by
    rw [← productMap_fst X (coverArrow T 𝒰 i), ← productMap_fst X (coverArrow T 𝒰 j),
      pullback.condition_assoc]
  let Z : Over (Spec ↧ℂ) := Over.mk
    (pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.snd X.hom (coverObj T 𝒰 i).hom ≫ (coverObj T 𝒰 i).hom)
  let g₁ : Z ⟶ coverObj T 𝒰 i := Over.homMk
    (pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.snd X.hom (coverObj T 𝒰 i).hom) (by simp [Z])
  let g₂ : Z ⟶ coverObj T 𝒰 j := Over.homMk
    (pullback.snd (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
      pullback.snd X.hom (coverObj T 𝒰 j).hom) (by
        change (_ ≫ _) ≫ 𝒰.f j ≫ T.hom = _ ≫ _ ≫ 𝒰.f i ≫ T.hom
        rw [Category.assoc, ← reassoc_of% hsq])
  have hcomm : g₁ ≫ coverArrow T 𝒰 i = g₂ ≫ coverArrow T 𝒰 j := by
    ext
    simp only [g₁, g₂, coverArrow, Over.comp_left, Over.homMk_left, Category.assoc]
    exact hsq
  let σ : pullback (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ⟶
      Product X Z :=
    pullback.lift
      (pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) ≫
        pullback.fst X.hom (coverObj T 𝒰 i).hom) (𝟙 _)
      (by simp only [Z, Over.mk_hom, Category.id_comp, Category.assoc, pullback.condition])
  have hσ₁ : σ ≫ productMap X g₁ =
      pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, productMap_fst]
      simp only [σ, pullback.lift_fst]
    · rw [Category.assoc, productMap_snd]
      simp only [σ, g₁, pullback.lift_snd_assoc, Category.id_comp, Over.homMk_left]
  have hσ₂ : σ ≫ productMap X g₂ =
      pullback.snd (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, productMap_fst]
      simp only [σ, pullback.lift_fst]
      exact hfst
    · rw [Category.assoc, productMap_snd]
      simp only [σ, g₂, pullback.lift_snd_assoc, Category.id_comp, Over.homMk_left]
  calc A.comap (pullback.fst (productMap X (coverArrow T 𝒰 i)) (productMap X (coverArrow T 𝒰 j)))
      = A.comap (σ ≫ productMap X g₁) := by rw [hσ₁]
    _ = (A.comap (productMap X g₁)).comap σ := Scheme.IdealSheafData.comap_comp _ _ _
    _ = (B.comap (productMap X g₂)).comap σ := by rw [h Z g₁ g₂ hcomm]
    _ = B.comap (σ ≫ productMap X g₂) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = B.comap (pullback.snd (productMap X (coverArrow T 𝒰 i))
          (productMap X (coverArrow T 𝒰 j))) := by rw [hσ₂]

end FixedHilbertZariskiSheafProofs

open FixedHilbertZariskiSheafProofs in
theorem fixedHilbertPresheaf_isZariskiSheaf_aux (X : Over (Spec ↧ℂ))
    (twist : ℕ → X.left.Modules) (P : Polynomial ℚ) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec ↧ℂ)) (fixedHilbertPresheaf X twist P) := by
  intro T S hS
  rw [GrothendieckTopology.mem_over_iff] at hS
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hS
  have hu : ∀ i, S.arrows (coverArrow T 𝒰 i) := fun i =>
    (Sieve.overEquiv_iff S (𝒰.f i)).mp (h𝒰 (𝒰.X i) (𝒰.f i) (Presieve.ofArrows.mk i))
  intro x hx
  -- two amalgamations agree on the base change of `𝒰`
  have huniq : ∀ t₁ t₂ : (fixedHilbertPresheaf X twist P).obj (Opposite.op T),
      x.IsAmalgamation t₁ → x.IsAmalgamation t₂ → t₁ = t₂ := fun t₁ t₂ h₁ h₂ =>
    Subtype.ext (HodgeLean.Foundations.Library.IdealSheaf.idealSheafData_eq_of_comap_openCover
      (productCover X T 𝒰) fun i =>
        (congrArg Subtype.val (h₁ _ (hu i))).trans (congrArg Subtype.val (h₂ _ (hu i))).symm)
  -- glue the members on the cover arrows
  obtain ⟨I, hI⟩ := HodgeLean.Foundations.Library.IdealSheaf.idealSheafData_exists_comap_openCover
    (productCover X T 𝒰) (fun i => (x (coverArrow T 𝒰 i) (hu i)).val) (fun i j =>
      comap_fst_eq_comap_snd X T 𝒰 i j _ _ fun _ g₁ g₂ hc =>
        congrArg Subtype.val (hx g₁ g₂ (hu i) (hu j) hc))
  have hI' : ∀ i, I.comap (productMap X (coverArrow T 𝒰 i)) = (x (coverArrow T 𝒰 i) (hu i)).val :=
    hI
  have hloc : ∀ (Q : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget Q],
      (∀ i, Q ((x (coverArrow T 𝒰 i) (hu i)).val.subschemeι ≫
        pullback.snd X.hom (coverObj T 𝒰 i).hom)) →
      Q (I.subschemeι ≫ pullback.snd X.hom T.hom) := by
    intro Q _ hQ
    refine prop_of_isPullback_openCover (I.subschemeι ≫ pullback.snd X.hom T.hom) 𝒰
      (fun i => (I.comapIso (productMap X (coverArrow T 𝒰 i))).hom ≫ pullback.snd _ _)
      (fun i => (I.comap (productMap X (coverArrow T 𝒰 i))).subschemeι ≫
        pullback.snd X.hom (coverObj T 𝒰 i).hom)
      (fun i => ideal_parameter_square X (coverArrow T 𝒰 i) I) fun i => ?_
    rw [hI' i]
    exact hQ i
  have hfam : IsFixedHilbertFamily X T twist P I := by
    refine ⟨@hloc @Flat (@HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance)
        fun i => (x _ (hu i)).property.1,
      @hloc @LocallyOfFinitePresentation
        (@HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance)
        fun i => (x _ (hu i)).property.2.1,
      @hloc @QuasiCompact (@HasAffineProperty.instIsZariskiLocalAtTarget _ _
        instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat)
        fun i => (x _ (hu i)).property.2.2.1,
      @hloc @QuasiSeparated (@HasAffineProperty.instIsZariskiLocalAtTarget _ _
        instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat)
        fun i => (x _ (hu i)).property.2.2.2.1, ?_⟩
    intro K _ _ s t
    haveI : Nonempty (Over.mk s).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
    haveI : Subsingleton (Over.mk s).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    obtain ⟨pt⟩ := (inferInstance : Nonempty (Over.mk s).left)
    obtain ⟨i, hi⟩ : ∃ i, 𝒰.idx (t.left pt) = i := ⟨_, rfl⟩
    have hr : Set.range t.left ⊆ Set.range (𝒰.f i) := by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y pt, ← hi]
      exact 𝒰.covers (t.left pt)
    let t' : Over.mk s ⟶ coverObj T 𝒰 i :=
      Over.homMk (IsOpenImmersion.lift (𝒰.f i) t.left hr) (by
        simp only [coverObj, Over.mk_hom, IsOpenImmersion.lift_fac_assoc]
        exact Over.w t)
    have ht : t' ≫ coverArrow T 𝒰 i = t := by
      ext
      simp only [t', coverArrow, Over.comp_left, Over.homMk_left, IsOpenImmersion.lift_fac]
    have heq : I.comap (productMap X t) =
        (x (coverArrow T 𝒰 i) (hu i)).val.comap (productMap X t') := by
      rw [← ht, ideal_pullback_comp, hI']
    have key := (x (coverArrow T 𝒰 i) (hu i)).property.2.2.2.2 K s t'
    rw [← heq] at key
    exact key
  have hamalg : x.IsAmalgamation ⟨I, hfam⟩ := by
    intro Y g hg
    apply Subtype.ext
    show I.comap (productMap X g) = (x g hg).val
    let 𝒲 : Y.left.OpenCover := pullbackOpenCover 𝒰 g.left
    refine HodgeLean.Foundations.Library.IdealSheaf.idealSheafData_eq_of_comap_openCover
      (productCover X Y 𝒲) fun i => ?_
    let v : coverObj Y 𝒲 i ⟶ coverObj T 𝒰 i :=
      Over.homMk (pullback.snd g.left (𝒰.f i)) (by
        have hc : pullback.snd g.left (𝒰.f i) ≫ 𝒰.f i = pullback.fst g.left (𝒰.f i) ≫ g.left :=
          pullback.condition.symm
        change pullback.snd g.left (𝒰.f i) ≫ 𝒰.f i ≫ T.hom = pullback.fst g.left (𝒰.f i) ≫ Y.hom
        rw [← Category.assoc, hc, Category.assoc, Over.w g])
    have hcomm : coverArrow Y 𝒲 i ≫ g = v ≫ coverArrow T 𝒰 i := by
      ext
      change pullback.fst g.left (𝒰.f i) ≫ g.left = pullback.snd g.left (𝒰.f i) ≫ 𝒰.f i
      exact pullback.condition
    show (I.comap (productMap X g)).comap (productMap X (coverArrow Y 𝒲 i)) =
      (x g hg).val.comap (productMap X (coverArrow Y 𝒲 i))
    rw [← ideal_pullback_comp, hcomm, ideal_pullback_comp, hI' i]
    exact congrArg Subtype.val (hx v (coverArrow Y 𝒲 i) (hu i) hg hcomm.symm)
  exact ⟨⟨I, hfam⟩, hamalg, fun t ht => huniq t _ ht hamalg⟩

end HodgeLean.Foundations.Library.Hilbert
