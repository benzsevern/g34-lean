module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelSubPicPresheaf
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
import HodgeLean.Foundations.Library.Families.WeilModuliU2RRSteps
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_of_iso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Geometric fibre rank of the relative polarization stabilizer -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank

private noncomputable def pullbackIsoOfComp {V W Y : Scheme.{0}} (a : V ⟶ W) (b : W ⟶ Y)
    (c : V ⟶ Y) (h : a ≫ b = c) (M : Y.Modules) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M) ≅
      (Scheme.Modules.pullback c).obj M :=
  (Scheme.Modules.pullbackComp a b).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M

private theorem locallyIsoOver_transport {X Y T : Scheme.{0}} {qX : X ⟶ T} {qY : Y ⟶ T}
    (a : Y ⟶ X) (ha : a ≫ qX = qY) {M N : X.Modules} {M' N' : Y.Modules}
    (eM : (Scheme.Modules.pullback a).obj M ≅ M')
    (eN : (Scheme.Modules.pullback a).obj N ≅ N')
    (h : Scheme.Modules.LocallyIsoOver qX M N) :
    Scheme.Modules.LocallyIsoOver qY M' N' := by
  intro t
  obtain ⟨U, ht, ⟨e⟩⟩ := h t
  have hle : qY ⁻¹ᵁ U ≤ a ⁻¹ᵁ (qX ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ha]
  let r := a.resLE (qX ⁻¹ᵁ U) (qY ⁻¹ᵁ U) hle
  have hr : r ≫ (qX ⁻¹ᵁ U).ι = (qY ⁻¹ᵁ U).ι ≫ a := Scheme.Hom.resLE_comp_ι _ _
  let F := Scheme.Modules.pullback (qY ⁻¹ᵁ U).ι
  have compare (P : X.Modules) :
      (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (qX ⁻¹ᵁ U).ι).obj P) ≅
        F.obj ((Scheme.Modules.pullback a).obj P) :=
    pullbackIsoOfComp r (qX ⁻¹ᵁ U).ι ((qY ⁻¹ᵁ U).ι ≫ a) hr P ≪≫
      ((Scheme.Modules.pullbackComp (qY ⁻¹ᵁ U).ι a).app P).symm
  exact ⟨U, ht, ⟨(F.mapIso eM).symm ≪≫ (compare M).symm ≪≫
    (Scheme.Modules.pullback r).mapIso e ≪≫ compare N ≪≫ F.mapIso eN⟩⟩

private theorem locallyIsoOver_iff_of_iso {X Y T : Scheme.{0}} {qX : X ⟶ T} {qY : Y ⟶ T}
    (a : Y ≅ X) (ha : a.hom ≫ qX = qY) {M N : X.Modules} {M' N' : Y.Modules}
    (eM : (Scheme.Modules.pullback a.hom).obj M ≅ M')
    (eN : (Scheme.Modules.pullback a.hom).obj N ≅ N') :
    Scheme.Modules.LocallyIsoOver qY M' N' ↔ Scheme.Modules.LocallyIsoOver qX M N := by
  have hainv : a.inv ≫ qY = qX := by rw [← ha, Iso.inv_hom_id_assoc]
  have inv (P : X.Modules) (P' : Y.Modules) (e : (Scheme.Modules.pullback a.hom).obj P ≅ P') :
      (Scheme.Modules.pullback a.inv).obj P' ≅ P :=
    (Scheme.Modules.pullback a.inv).mapIso e.symm ≪≫
      pullbackIsoOfComp a.inv a.hom (𝟙 X) a.inv_hom_id P ≪≫
      (Scheme.Modules.pullbackId X).app P
  exact ⟨locallyIsoOver_transport a.inv hainv (inv M M' eM) (inv N N' eN),
    locallyIsoOver_transport a.hom ha eM eN⟩

private theorem stabilizer_iff_of_isPullback {g d n : ℕ} {B C : Type} [CommRing B] [CommRing C]
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n C)
    (σ : B →+* C) (a : Y.A ⟶ X.A)
    (ha : IsPullback a Y.f X.f (Spec.map (CommRingCat.ofHom σ)))
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of C))
      (x y : SchemeHomOver t Y.f),
      (Y.L.mul t x y).1 ≫ a =
        (X.L.mul (t ≫ Spec.map (CommRingCat.ofHom σ))
          ⟨x.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, y.2]⟩).1)
    (ePol : (Scheme.Modules.pullback a).obj X.pol ≅ Y.pol)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of C)) (y : SchemeHomOver t Y.f) :
    Y.L.IsInStabilizer Y.pol t y ↔
      X.L.IsInStabilizer X.pol (t ≫ Spec.map (CommRingCat.ofHom σ))
        ⟨y.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, y.2]⟩ := by
  let β := Spec.map (CommRingCat.ofHom σ)
  let x : SchemeHomOver (t ≫ β) X.f :=
    ⟨y.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, y.2]⟩
  change Y.L.IsInStabilizer Y.pol t y ↔ X.L.IsInStabilizer X.pol (t ≫ β) x
  have hP := ((IsPullback.of_hasPullback Y.f t).flip.paste_vert ha.flip).flip
  let e := hP.isoPullback
  have e_fst : e.hom ≫ pullback.fst X.f (t ≫ β) = pullback.fst Y.f t ≫ a :=
    hP.isoPullback_hom_fst
  have e_snd : e.hom ≫ pullback.snd X.f (t ≫ β) = pullback.snd Y.f t :=
    hP.isoPullback_hom_snd
  have et : e.hom ≫ (pullback.snd X.f (t ≫ β) ≫ t ≫ β) =
      (pullback.snd Y.f t ≫ t) ≫ β := by
    rw [← Category.assoc, e_snd, Category.assoc]
  have e_mul : e.hom ≫ X.L.mulRight (t ≫ β) x = Y.L.mulRight t y ≫ a := by
    rw [RelativeGroupLaw.mulRight, RelativeGroupLaw.mulRight, hmul]
    have h := congrArg Subtype.val (X.L.mul_natural _ _ e.hom et
      (X.L.fstPoint (t ≫ β)) (X.L.sndPoint (t ≫ β) x))
    refine h.trans ?_
    apply congrArg Subtype.val
    apply congrArg₂ (X.L.mul ((pullback.snd Y.f t ≫ t) ≫ β))
    · exact Subtype.ext e_fst
    · apply Subtype.ext
      change e.hom ≫ pullback.snd X.f (t ≫ β) ≫ y.1 ≫ a =
        (pullback.snd Y.f t ≫ y.1) ≫ a
      simp only [Category.assoc, reassoc_of% e_snd]
  have compare (p : pullback X.f (t ≫ β) ⟶ X.A) (q : pullback Y.f t ⟶ Y.A)
      (hpq : e.hom ≫ p = q ≫ a) :
      (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback p).obj X.pol) ≅
        (Scheme.Modules.pullback q).obj Y.pol :=
    pullbackIsoOfComp e.hom p (q ≫ a) hpq X.pol ≪≫
      ((Scheme.Modules.pullbackComp q a).app X.pol).symm ≪≫
      (Scheme.Modules.pullback q).mapIso ePol
  exact locallyIsoOver_iff_of_iso e e_snd (compare _ _ e_mul) (compare _ _ e_fst)

private theorem isFinite_finrank_of_stabilizer_over_isAlgClosed {g d n : ℕ} {k : Type}
    [Field k] [IsAlgClosed k] (X : PolarisedAbelianScheme g d n k) {K : Scheme.{0}}
    (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    IsFinite (i ≫ X.f) ∧ (i ≫ X.f).finrank (IsLocalRing.closedPoint k) = d ^ 2 := by
  letI : Smooth X.f := X.bundle.smooth
  letI : SmoothOfRelativeDimension g X.f :=
    X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim_fibre
  obtain ⟨U, -⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq k X.f X.bundle g
  have hχ := WeilModuliU2RRSteps.geomFibreH0Finrank_eq_eulerChar X X.pol
    X.pol_isInvertible X.pol_veryAmple U
  rw [X.pol_finrank k (RingHom.id k)] at hχ
  have hpos := WeilModuliU2RRSteps.geomFibreH0Finrank_pos X X.pol X.pol_isInvertible X.pol_veryAmple
  rw [X.pol_finrank k (RingHom.id k)] at hpos
  obtain ⟨K', i', hi', hfin', hrep'⟩ :=
    X.L.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
      k X.bundle X.pol X.pol_isInvertible U (by rw [← hχ]; exact_mod_cast hpos.ne')
  obtain ⟨j, hj⟩ := (hrep' (i ≫ X.f) ⟨i, rfl⟩).2
    ((hrep (i ≫ X.f) ⟨i, rfl⟩).1 ⟨𝟙 K, Category.id_comp i⟩)
  letI : IsClosedImmersion (j ≫ i') := by rwa [hj]
  letI : IsClosedImmersion j := IsClosedImmersion.of_comp j i'
  letI : IsFinite (i ≫ X.f) := by
    have he : j ≫ (i' ≫ X.f) = i ≫ X.f := by rw [← Category.assoc, hj]
    rw [← he]
    exact MorphismProperty.comp_mem @IsFinite j (i' ≫ X.f) inferInstance hfin'
  have hRR := AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_forall_iff_isInStabilizer_type0
    k X.f X.L X.comm X.bundle g U X.pol X.pol_isInvertible i hi inferInstance (fun R _ t x => hrep t x)
  rw [← hχ] at hRR
  exact ⟨inferInstance, by exact_mod_cast hRR.symm⟩

private theorem geometric_fibre_of_stabilizer {g d n : ℕ} {B k : Type} [CommRing B]
    [Field k] [IsAlgClosed k] (X : PolarisedAbelianScheme g d n B) {K : Scheme.{0}}
    (i : K ⟶ X.A) [IsClosedImmersion i]
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x)
    (sk : B →+* k) :
    ∃ (P : Scheme.{0}) (p : P ⟶ K) (q : P ⟶ Spec (CommRingCat.of k)),
      IsPullback p q (i ≫ X.f) (Spec.map (CommRingCat.ofHom sk)) ∧
      IsFinite q ∧ q.finrank (IsLocalRing.closedPoint k) = d ^ 2 := by
  obtain ⟨Y, a, ha, hmul, -, ⟨ePol⟩⟩ := X.exists_isPullback sk
  let j := pullback.snd i a
  have hj := IsPullback.of_hasPullback i a
  have hrepY {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (y : SchemeHomOver t Y.f) :
      (∃ l : T ⟶ pullback i a, l ≫ j = y.1) ↔ Y.L.IsInStabilizer Y.pol t y := by
    rw [stabilizer_iff_of_isPullback X Y sk a ha hmul ePol t y, ← hrep]
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨l ≫ pullback.fst i a, by rw [Category.assoc, hj.w, ← Category.assoc, hl]⟩
    · rintro ⟨l, hl⟩
      exact ⟨pullback.lift l y.1 hl, pullback.lift_snd _ _ _⟩
  obtain ⟨hfin, hrank⟩ :=
    isFinite_finrank_of_stabilizer_over_isAlgClosed Y j inferInstance hrepY
  exact ⟨_, pullback.fst i a, j ≫ Y.f, hj.paste_vert ha, hfin, hrank⟩

/-- A closed polarization stabilizer is finite, and each geometric fibre has rank
equal to the square of the geometric section dimension. Given flatness, these
are the ranks of the relative morphism.
Source: Mumford, Abelian Varieties (1970), §23, proof of Theorem 4. -/
public theorem isFinite_finrank_of_flat_stabilizer {g d n : ℕ} {B : Type}
    [CommRing B] (X : PolarisedAbelianScheme g d n B) {K : Scheme.{0}}
    (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    IsFinite (i ≫ X.f) ∧ (Flat (i ≫ X.f) → ∀ s, (i ≫ X.f).finrank s = d ^ 2) := by
  let S := Spec (CommRingCat.of B)
  have geom (s : S) :
      ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (sk : B →+* k),
        ∀ z : Spec (CommRingCat.of k), (Spec.map (CommRingCat.ofHom sk)) z = s := by
    let k := AlgebraicClosure (S.residueField s)
    let β : Spec (CommRingCat.of k) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) k)) ≫ S.fromSpecResidueField s
    refine ⟨k, inferInstance, inferInstance, (Spec.preimage β).hom, fun z => ?_⟩
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    exact S.fromSpecResidueField_apply s _
  letI : IsProper X.f := X.bundle.proper
  letI : LocallyQuasiFinite (i ≫ X.f) := by
    refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr (fun s => ?_)
    obtain ⟨k, _, _, sk, hs⟩ := geom s
    obtain ⟨P, p, q, hp, hfin, -⟩ := geometric_fibre_of_stabilizer X i hrep sk
    have hP : Finite P := Set.finite_univ_iff.mp (Set.Finite.subset
      (q.finite_preimage_singleton (IsLocalRing.closedPoint k))
      (fun z _ => Subsingleton.elim (q z) _))
    refine (Set.finite_range p).subset (fun x hx => ?_)
    let β := Spec.map (CommRingCat.ofHom sk)
    have hr : Set.range β = {s} := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact hs w
      · rintro rfl
        exact ⟨IsLocalRing.closedPoint k, hs _⟩
    have hx' : x ∈ Set.range (pullback.fst (i ≫ X.f) β) := by
      rw [Scheme.Pullback.range_fst, hr]
      exact hx
    obtain ⟨z, rfl⟩ := hx'
    refine ⟨hp.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hp.isoPullback_inv_fst]
  letI : IsFinite (i ≫ X.f) := IsFinite.of_isProper_of_locallyQuasiFinite (i ≫ X.f)
  refine ⟨inferInstance, fun _ s => ?_⟩
  obtain ⟨k, _, _, sk, hs⟩ := geom s
  obtain ⟨P, p, q, hp, -, hrank⟩ := geometric_fibre_of_stabilizer X i hrep sk
  have hr := Scheme.Hom.finrank_of_isPullback p q _ _ hp (IsLocalRing.closedPoint k)
  exact (congrArg (i ≫ X.f).finrank (hs (IsLocalRing.closedPoint k)).symm).trans
    (hr.symm.trans hrank)

/-- A very ample bundle is ample by sections, using tensor exponent one.
Source: Hartshorne, Algebraic Geometry (1977), II, Theorem 7.6. -/
public theorem isAmpleBySections_of_closedImmersionBySections {B : Type u} [CommRing B]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} {M : A.Modules}
    (hM : Scheme.Modules.ClosedImmersionBySections M f) : IsAmpleBySections M f := by
  obtain ⟨N, presentation, hclosed⟩ := hM
  obtain ⟨presentation', hproj, -⟩ :=
    presentation.exists_of_iso (Scheme.Modules.tensorPowOneIso M).symm
  refine ⟨1, one_pos, N, presentation', ?_⟩
  rwa [hproj]

open MonoidalCategory Scheme.Modules in
private theorem locallyIsoOver_tensor_right {X T : Scheme.{u}} {q : X ⟶ T}
    {M N : X.Modules} (h : LocallyIsoOver q M N) (D : X.Modules) :
    LocallyIsoOver q (M ⊗ D) (N ⊗ D) := by
  intro t
  obtain ⟨U, ht, ⟨e⟩⟩ := h t
  exact ⟨U, ht, ⟨pullbackTensorObjIso _ _ _ ≪≫ (e ⊗ᵢ Iso.refl _) ≪≫
    (pullbackTensorObjIso _ _ _).symm⟩⟩

open MonoidalCategory Scheme.Modules in
private theorem locallyIsoOver_pullback_unit {X T : Scheme.{u}} (q : X ⟶ T)
    {D : T.Modules} (hD : D.IsInvertible) :
    LocallyIsoOver q ((Scheme.Modules.pullback q).obj D) (𝟙_ X.Modules) := by
  intro t
  obtain ⟨U, ht, ⟨e⟩⟩ := hD.exists_trivialization t
  have hq : (q ⁻¹ᵁ U).ι ≫ q = (q ∣_ U) ≫ U.ι := (morphismRestrict_ι q U).symm
  exact ⟨U, ht, ⟨(pullbackComp _ _).app D ≪≫ (pullbackCongr hq).app D ≪≫
    ((pullbackComp _ _).app D).symm ≪≫ (Scheme.Modules.pullback (q ∣_ U)).mapIso e ≪≫
    pullbackUnitIso _ ≪≫ (pullbackUnitIso _).symm⟩⟩

open MonoidalCategory Scheme.Modules AlgebraicGeometry.Polarisation in
/-- The Mumford bundle along a test point represents the zero class modulo
base-local isomorphism exactly when the point preserves the original bundle.
Source: FLT (2026), commit 6e837e75, `isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit`
(checked against source, with arbitrary base rings and test schemes here). -/
public theorem isInStabilizer_iff_mumford_slice_locallyIsoOver_unit {B : Type u} [CommRing B]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    {M : A.Modules} (hM : M.IsInvertible)
    (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f) :
    L.IsInStabilizer M t x ↔
      LocallyIsoOver (pullback.snd f t)
        ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L M))
        (𝟙_ (pullback f t).Modules) := by
  let q : pullback f t ⟶ T := pullback.snd f t
  let s : pullback f t ⟶ pullback f f := sliceAt f x
  have hs₁ : s ≫ pullback.fst f f = pullback.fst f t := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd f f = q ≫ x.1 := pullback.lift_snd _ _ _
  have hover : s ≫ (pullback.fst f f ≫ f) = q ≫ t := by
    rw [← Category.assoc, hs₁, pullback.condition]
  have hmul : s ≫ addMor f L = L.mulRight t x := by
    have h := L.mul_natural (pullback.fst f f ≫ f) (q ≫ t) s hover
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
    have h₁ : schemeHomOverComp s hover ⟨pullback.fst f f, rfl⟩ = L.fstPoint t :=
      Subtype.ext hs₁
    have h₂ : schemeHomOverComp s hover ⟨pullback.snd f f, pullback.condition.symm⟩ =
        L.sndPoint t x := Subtype.ext hs₂
    rw [h₁, h₂] at h
    exact congrArg Subtype.val h
  let M₀ := (Scheme.Modules.pullback (pullback.fst f t)).obj M
  let Mₓ := (Scheme.Modules.pullback (L.mulRight t x)).obj M
  let D₀ := (Scheme.Modules.pullback (pullback.fst f t)).obj (dual M)
  let N := (Scheme.Modules.pullback x.1).obj (dual M)
  let Nₓ := (Scheme.Modules.pullback q).obj N
  let W := D₀ ⊗ Nₓ
  have compare {a : pullback f f ⟶ A} {b : pullback f t ⟶ A} (hab : s ≫ a = b)
      (F : A.Modules) :
      (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback a).obj F) ≅
        (Scheme.Modules.pullback b).obj F :=
    (pullbackComp _ _).app F ≪≫ (pullbackCongr hab).app F
  have eₓ : (Scheme.Modules.pullback s).obj (mumfordBundle f L M) ≅ Mₓ ⊗ W :=
    pullbackTensorObjIso _ _ _ ≪≫ (compare hmul M ⊗ᵢ
      (pullbackTensorObjIso _ _ _ ≪≫ (compare hs₁ (dual M) ⊗ᵢ
        (compare hs₂ (dual M) ≪≫ ((pullbackComp q x.1).app (dual M)).symm))))
  obtain ⟨hD, ⟨eD⟩⟩ := hM.dual_monoidalV2
  have evaluation : M₀ ⊗ D₀ ≅ 𝟙_ (pullback f t).Modules :=
    (pullbackTensorObjIso _ _ _).symm ≪≫ (Scheme.Modules.pullback _).mapIso eD ≪≫
      pullbackTensorUnitObjIso _
  have h₀ : LocallyIsoOver q (M₀ ⊗ W) (𝟙_ _) :=
    (LocallyIsoOver.of_iso q ((α_ M₀ D₀ Nₓ).symm ≪≫
      (evaluation ⊗ᵢ Iso.refl Nₓ) ≪≫ λ_ Nₓ)).trans
      (locallyIsoOver_pullback_unit q (hD.pullback x.1))
  have hW : W.IsInvertible :=
    IsInvertible.tensor_monoidalV2 (hD.pullback _) ((hD.pullback x.1).pullback q)
  obtain ⟨_, ⟨eW⟩⟩ := hW.dual_monoidalV2
  have restore (F : (pullback f t).Modules) : F ≅ (F ⊗ W) ⊗ dual W :=
    (ρ_ F).symm ≪≫ (Iso.refl F ⊗ᵢ eW.symm) ≪≫ (α_ F W (dual W)).symm
  constructor
  · intro hx
    exact (LocallyIsoOver.of_iso q eₓ).trans
      ((locallyIsoOver_tensor_right hx W).trans h₀)
  · intro hx
    have h : LocallyIsoOver q (Mₓ ⊗ W) (M₀ ⊗ W) :=
      (LocallyIsoOver.of_iso q eₓ.symm).trans (hx.trans h₀.symm)
    exact (LocallyIsoOver.of_iso q (restore Mₓ)).trans
      ((locallyIsoOver_tensor_right h (dual W)).trans
        (LocallyIsoOver.of_iso q (restore M₀).symm))

open RelPicard Scheme.Modules in
private noncomputable def poincareZeroIso {B : Type u} [CommRing B]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} {ε : SchemeHomOver (𝟙 _) f}
    {P : SubPicCondition f ε} {D : RelativePic0Designation B f} (h : RepresentsRelSubPic f ε P D)
    (t : T ⟶ Spec (CommRingCat.of B)) :
    (h.poincare.pullbackAlong
      (⟨t ≫ D.zeroSection, by rw [Category.assoc, D.zeroSection_toBase, Category.comp_id]⟩ :
        SchemeHomOver t D.toBase)).L ≅ (RigidifiedLineBundle.unit (c := f) (ε := ε) t).L := by
  let e : SchemeHomOver (𝟙 _) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
  let s : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  exact (h.poincare.pullbackAlongPullbackAlongIso e s).symm ≪≫
    (Scheme.Modules.pullback (baseChangeSnd f s)).mapIso h.zero.some ≪≫ pullbackUnitIso _

open RelPicard Scheme.Modules in
private theorem eq_zero_iff_poincare_locallyIsoOver_unit {B : Type u} [CommRing B]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} {ε : SchemeHomOver (𝟙 _) f}
    {P : SubPicCondition f ε} {D : RelativePic0Designation B f} (h : RepresentsRelSubPic f ε P D)
    {t : T ⟶ Spec (CommRingCat.of B)} (y : SchemeHomOver t D.toBase) :
    y.1 = t ≫ D.zeroSection ↔
      LocallyIsoOver (pullback.snd f t) (h.poincare.pullbackAlong y).L
        (RigidifiedLineBundle.unit (c := f) (ε := ε) t).L := by
  constructor
  · intro hy
    let z : SchemeHomOver t D.toBase :=
      ⟨t ≫ D.zeroSection, by rw [Category.assoc, D.zeroSection_toBase, Category.comp_id]⟩
    obtain rfl : y = z := Subtype.ext hy
    exact LocallyIsoOver.of_iso _ (poincareZeroIso h t)
  · intro hy
    let q : pullback f t ⟶ T := pullback.snd f t
    apply Scheme.hom_ext_of_forall
    intro a
    obtain ⟨U, ha, ⟨e⟩⟩ := hy a
    refine ⟨U, ha, ?_⟩
    let tU : U.toScheme ⟶ Spec (CommRingCat.of B) := U.ι ≫ t
    let i : SchemeHomOver tU t := ⟨U.ι, rfl⟩
    let b := baseChangeSnd f i
    have hf : b ≫ pullback.fst f t = pullback.fst f tU := by
      simp only [b, baseChangeSnd, pullback.map, pullback.lift_fst, Category.comp_id]
    have hs : (pullback.snd f tU) ≫ U.ι = b ≫ q := by
      simp only [b, q, baseChangeSnd, pullback.map, pullback.lift_snd, i]
    have hp : IsPullback (pullback.snd f tU) b U.ι q :=
      ((IsPullback.of_hasPullback f t).flip.paste_vert_iff hs).mp
        (by rw [hf]; exact (IsPullback.of_hasPullback f tU).flip)
    let j := hp.isoIsPullback _ _ (isPullback_morphismRestrict q U)
    have hj : j.hom ≫ (q ⁻¹ᵁ U).ι = b :=
      hp.isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict q U)
    let F := (h.poincare.pullbackAlong y).L
    have eU : (Scheme.Modules.pullback b).obj F ≅
        (RigidifiedLineBundle.unit (c := f) (ε := ε) tU).L :=
      (pullbackCongr hj.symm).app F ≪≫ ((pullbackComp _ _).app F).symm ≪≫
        (Scheme.Modules.pullback j.hom).mapIso (e ≪≫ pullbackUnitIso _) ≪≫ pullbackUnitIso _
    let zU : SchemeHomOver tU D.toBase :=
      ⟨tU ≫ D.zeroSection, by rw [Category.assoc, D.zeroSection_toBase, Category.comp_id]⟩
    have hclass (g : SchemeHomOver tU D.toBase)
        (e' : (h.poincare.pullbackAlong g).L ≅
          (RigidifiedLineBundle.unit (c := f) (ε := ε) tU).L) :
        g = h.classify tU _ (P.unit_mem tU) :=
      h.classify_unique tU _ (P.unit_mem tU) g ⟨e'⟩
    have hpos := hclass (postComp y i) ((h.poincare.pullbackAlongPullbackAlongIso y i).symm ≪≫ eU)
    have hzero := hclass zU (poincareZeroIso h tU)
    exact (congrArg Subtype.val (hpos.trans hzero.symm)).trans (Category.assoc _ _ _)

open MonoidalCategory RelPicard Scheme.Modules AlgebraicGeometry.Polarisation in
/-- A morphism classified by the Mumford bundle up to a base line has the
polarization stabilizer as its zero fibre on every test scheme.
Source: Lan, Arithmetic Compactifications (2021 revision), Construction 1.3.2.7;
FLT (2026), commit 6e837e75, `RepresentsRelSubPic` (checked against source). -/
public theorem eq_zero_iff_isInStabilizer_of_poincare_mumfordBundle {B : Type u} [CommRing B]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} {ε : SchemeHomOver (𝟙 _) f}
    {P : SubPicCondition f ε} {D : RelativePic0Designation B f} (h : RepresentsRelSubPic f ε P D)
    (L : RelativeGroupLaw B f) {M : A.Modules} (hM : M.IsInvertible)
    (φ : SchemeHomOver f D.toBase) {N : A.Modules} (hN : N.IsInvertible)
    (eφ : (h.poincare.pullbackAlong φ).L ≅
      mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f) :
    x.1 ≫ φ.1 = t ≫ D.zeroSection ↔ L.IsInStabilizer M t x := by
  let q : pullback f t ⟶ T := pullback.snd f t
  let s : pullback f t ⟶ pullback f f := sliceAt f x
  have hs : baseChangeSnd f x = s := by
    unfold baseChangeSnd s sliceAt pullback.map
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, Category.comp_id]
    · rw [pullback.lift_snd, pullback.lift_snd]
  have hq : s ≫ pullback.snd f f = q ≫ x.1 := pullback.lift_snd _ _ _
  let F := (Scheme.Modules.pullback s).obj (mumfordBundle f L M)
  let G := (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback x.1).obj N)
  have e : (h.poincare.pullbackAlong (postComp φ x)).L ≅ F ⊗ G :=
    (h.poincare.pullbackAlongPullbackAlongIso φ x).symm ≪≫
      (Scheme.Modules.pullback _).mapIso eφ ≪≫
      (pullbackCongr hs).app _ ≪≫ pullbackTensorObjIso s _ _ ≪≫
      (Iso.refl F ⊗ᵢ ((pullbackComp _ _).app N ≪≫ (pullbackCongr hq).app N ≪≫
        ((pullbackComp _ _).app N).symm))
  have hG : LocallyIsoOver q (F ⊗ G) F :=
    (LocallyIsoOver.of_iso q (β_ F G)).trans
      ((locallyIsoOver_tensor_right (locallyIsoOver_pullback_unit q (hN.pullback x.1)) F).trans
        (LocallyIsoOver.of_iso q (λ_ F)))
  have he := (LocallyIsoOver.of_iso q e).trans hG
  exact (eq_zero_iff_poincare_locallyIsoOver_unit h (postComp φ x)).trans
    ((⟨fun h0 => he.symm.trans h0, fun h0 => he.trans h0⟩ :
      LocallyIsoOver q (h.poincare.pullbackAlong (postComp φ x)).L (𝟙_ _) ↔
        LocallyIsoOver q F (𝟙_ _)).trans
      (isInStabilizer_iff_mumford_slice_locallyIsoOver_unit L hM t x).symm)

/-- The representing inclusion identifies the stabilizer with the pullback of
the polarization class map along its identity section.
Source: Lan, Arithmetic Compactifications (2021 revision), Construction 1.3.2.7;
Mathlib, `CategoryTheory.IsPullback.of_isLimit` and stability of flatness under base change. -/
public theorem flat_stabilizer_of_flat_polarisation_class_map {B : Type u} [CommRing B]
    {A K D : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (M : A.Modules) (i : K ⟶ A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ L.IsInStabilizer M t x)
    (p : D ⟶ Spec (CommRingCat.of B)) (e : Spec (CommRingCat.of B) ⟶ D) (φ : A ⟶ D)
    (he : e ≫ p = 𝟙 _) (hφf : φ ≫ p = f) (hφ : Flat φ)
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f),
      x.1 ≫ φ = t ≫ e ↔ L.IsInStabilizer M t x) : Flat (i ≫ f) := by
  classical
  have hcomm : i ≫ φ = (i ≫ f) ≫ e :=
    (hker (i ≫ f) ⟨i, rfl⟩).2 ((hrep (i ≫ f) ⟨i, rfl⟩).1 ⟨𝟙 K, Category.id_comp i⟩)
  have fst_over (c : PullbackCone φ e) : c.fst ≫ f = c.snd := by
    rw [← hφf, ← Category.assoc, c.condition, Category.assoc, he, Category.comp_id]
  have existsLift (c : PullbackCone φ e) : ∃ l : c.pt ⟶ K, l ≫ i = c.fst :=
    (hrep c.snd ⟨c.fst, fst_over c⟩).2 ((hker c.snd ⟨c.fst, fst_over c⟩).1 c.condition)
  let lift (c : PullbackCone φ e) : c.pt ⟶ K := (existsLift c).choose
  have lift_fst (c : PullbackCone φ e) : lift c ≫ i = c.fst := (existsLift c).choose_spec
  have hp : IsPullback i (i ≫ f) φ e := IsPullback.of_isLimit
    (PullbackCone.IsLimit.mk hcomm lift lift_fst
      (fun c => by rw [← Category.assoc, lift_fst, fst_over])
      (fun c m hm _ => (cancel_mono i).mp (hm.trans (lift_fst c).symm)))
  exact MorphismProperty.of_isPullback (P := @Flat) hp hφ

#print axioms isFinite_finrank_of_flat_stabilizer
#print axioms isInStabilizer_iff_mumford_slice_locallyIsoOver_unit
#print axioms eq_zero_iff_isInStabilizer_of_poincare_mumfordBundle
#print axioms flat_stabilizer_of_flat_polarisation_class_map

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank
