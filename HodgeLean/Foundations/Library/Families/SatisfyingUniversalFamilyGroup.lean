module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Families.AbelianSchemeGluingDefs
public import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj

@[expose] public section

/-! # Group data on the relative gluing datum of a fine moduli scheme (A2u-2P round 2, step G)

The group object of a piece is built on `Over U` (not `Over (Spec Γ(M, U))`) by Yoneda: the
presheaf of groups of points of the piece's FLT group law, pulled back along `Over.map` of
`isoSpec`, is represented by the piece over `U` (`transportGrpObj`). Its unit and multiplication
are the FLT unit and product of the projections (`transport_one_left`, `transport_mul_left`), so a
base-change morphism of FLT pieces (`IsLocalPullbackHom`) respects both (`transport_one_transition`,
`transport_mul_transition`). Together with smoothness, properness and geometric integrality moved
along `isoSpec` (`of_comp_iso_inv`) this is A2u-1's `AffineLocalAbelianData` on `gluingData`
(`affineLocalAbelianData`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- A property stable under base change passes from `f` to `f ≫ e.inv` for an isomorphism `e`.
Source: Mathlib `CategoryTheory.MorphismProperty.IsStableUnderBaseChange` and
`CategoryTheory.IsPullback.of_horiz_isIso` (checked against Mathlib source). Source: Mumford et al.,
*Geometric Invariant Theory*, 3rd ed. (1994), Ch. 0, §1 (citation not checked against the text). -/
theorem of_comp_iso_inv {P : MorphismProperty Scheme.{0}} [P.IsStableUnderBaseChange]
    {A Y Z : Scheme.{0}} {f : A ⟶ Z} (e : Y ≅ Z) (hf : P f) : P (f ≫ e.inv) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 A) (f ≫ e.inv) f e.hom) hf

/-- The unit of a relative group law only depends on the base morphism.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw` (definition,
checked against source). -/
theorem one_val_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : GoodReductionJacobian.RelativeGroupLaw S f) {T : Scheme.{0}}
    {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂) : (L.one t₁).1 = (L.one t₂).1 := by
  subst ht
  rfl

section Transport

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- The presheaf of groups of points of `L` on `Over Y`, through an isomorphism `e : Y ≅ Spec R`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.yonedaGrpObjPresheaf` (checked against source). -/
def transportPresheaf (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) : (Over Y)ᵒᵖ ⥤ GrpCat.{0} :=
  (Over.map e.hom).op ⋙ L.yonedaGrpObjPresheaf

/-- Morphisms to `f ≫ e.inv` over `Y` are points of `f` over `Spec R`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `overHomEquivSchemeHomOver`
(checked against source). -/
def transportHomEquiv {Y : Scheme.{0}} (e : Y ≅ Spec (CommRingCat.of R)) (T : Over Y) :
    (T ⟶ Over.mk (f ≫ e.inv)) ≃ SchemeHomOver (T.hom ≫ e.hom) f where
  toFun φ := ⟨φ.left, (by simp : φ.left ≫ f = (φ.left ≫ f ≫ e.inv) ≫ e.hom).trans
    (congrArg (· ≫ e.hom) (Over.w φ))⟩
  invFun x := Over.homMk x.1 (by
    change x.1 ≫ f ≫ e.inv = T.hom
    rw [← Category.assoc, x.2, Category.assoc, e.hom_inv_id, Category.comp_id])
  left_inv φ := Over.OverMorphism.ext rfl
  right_inv x := Subtype.ext rfl

/-- `f ≫ e.inv` represents the presheaf of points of `L` on `Over Y`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.overMkRepresentableBy` (checked against source). -/
def transportRepresentableBy (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) :
    (transportPresheaf L e ⋙ forget GrpCat).RepresentableBy (Over.mk (f ≫ e.inv)) where
  homEquiv {T} := transportHomEquiv e T
  homEquiv_comp _ _ := Subtype.ext rfl

/-- The group object on `f ≫ e.inv` in `Over Y` given by `L`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw.grpObjOverMk`
(checked against source); Mathlib `GrpObj.ofRepresentableBy`. -/
abbrev transportGrpObj (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) : GrpObj (Over.mk (f ≫ e.inv)) :=
  GrpObj.ofRepresentableBy (Over.mk (f ≫ e.inv)) (transportPresheaf L e)
    (transportRepresentableBy L e)

/-- The multiplication of `transportGrpObj` is the FLT product of the two projections.
Source: Mathlib `MonObj.ofRepresentableBy` (definition, checked against Mathlib source). -/
theorem transport_mul_left (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) :
    letI := transportGrpObj L e
    (μ[Over.mk (f ≫ e.inv)]).left =
      (L.mul _ (transportHomEquiv e _ (fst (Over.mk (f ≫ e.inv)) (Over.mk (f ≫ e.inv))))
        (transportHomEquiv e _ (snd (Over.mk (f ≫ e.inv)) (Over.mk (f ≫ e.inv))))).1 :=
  rfl

/-- The unit of `transportGrpObj` is the FLT unit.
Source: Mathlib `MonObj.ofRepresentableBy` (definition, checked against Mathlib source). -/
theorem transport_one_left (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) :
    letI := transportGrpObj L e
    (η[Over.mk (f ≫ e.inv)]).left = (L.one ((𝟙_ (Over Y)).hom ≫ e.hom)).1 :=
  rfl

/-- `transportHomEquiv` turns the product of `transportGrpObj` into the FLT product.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.overHomToSchemeHomOver_mul` (checked against source); Mathlib
`yonedaGrpObjIsoOfRepresentableBy`. -/
theorem transportHomEquiv_mul (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) (T : Over Y) (a b : T ⟶ Over.mk (f ≫ e.inv)) :
    letI := transportGrpObj L e
    transportHomEquiv e T (a * b) =
      L.mul _ (transportHomEquiv e T a) (transportHomEquiv e T b) := by
  letI := transportGrpObj L e
  exact ((yonedaGrpObjIsoOfRepresentableBy (Over.mk (f ≫ e.inv)) (transportPresheaf L e)
    (transportRepresentableBy L e)).hom.app (Opposite.op T)).hom.map_mul a b

/-- A commutative FLT group law gives a commutative group object.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.isCommMonObj_grpObjOverMk_iff_mul_comm` (checked against source). -/
theorem transport_isCommMonObj (L : GoodReductionJacobian.RelativeGroupLaw R f) {Y : Scheme.{0}}
    (e : Y ≅ Spec (CommRingCat.of R)) (hc : L.IsCommutative) :
    letI := transportGrpObj L e
    IsCommMonObj (Over.mk (f ≫ e.inv)) := by
  letI := transportGrpObj L e
  rw [isCommMonObj_iff_isMulCommutative]
  intro X
  constructor
  constructor
  intro a b
  apply (transportHomEquiv e X).injective
  rw [transportHomEquiv_mul L e X a b, transportHomEquiv_mul L e X b a]
  exact hc _ _ _

end Transport

/-- A base-change morphism respects the units of the FLT group laws.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw.one_natural`
(checked against source). -/
theorem one_comp_of_isLocalPullbackHom {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    {σ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)} {u : PolarisedAbelianScheme g d n S}
    {u' : PolarisedAbelianScheme g d n S'} {c : u'.A ⟶ u.A} (h : IsLocalPullbackHom σ u u' c)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) :
    (u'.L.one t).1 ≫ c = (u.L.one (t ≫ σ)).1 := by
  obtain ⟨hc, hmul, _, _⟩ := h
  letI := u.L.pointGroup (t ≫ σ)
  let p : SchemeHomOver (t ≫ σ) u.f :=
    ⟨(u'.L.one t).1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, (u'.L.one t).2]⟩
  have hp : p * p = p := Subtype.ext ((hmul t (u'.L.one t) (u'.L.one t)).symm.trans
    (congrArg (fun z ↦ z.1 ≫ c) (u'.L.one_mul t (u'.L.one t))))
  exact congrArg Subtype.val (mul_eq_left.mp hp)

/-- A base-change morphism respects the units of the transported group objects.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw.one_natural`
(checked against source); Mathlib `MonObj.ofRepresentableBy`. -/
theorem transport_one_transition {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    {Y Y' : Scheme.{0}} (e : Y ≅ Spec (CommRingCat.of S)) (e' : Y' ≅ Spec (CommRingCat.of S'))
    {σ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of S')} {j : Y ⟶ Y'}
    (hj : e.hom ≫ σ = j ≫ e'.hom) {c : u.A ⟶ u'.A} (hc : IsLocalPullbackHom σ u' u c) :
    letI := transportGrpObj u.L e
    letI := transportGrpObj u'.L e'
    (η[Over.mk (u.f ≫ e.inv)]).left ≫ c = j ≫ (η[Over.mk (u'.f ≫ e'.inv)]).left := by
  rw [transport_one_left u.L e, transport_one_left u'.L e']
  refine (one_comp_of_isLocalPullbackHom hc ((𝟙_ (Over Y)).hom ≫ e.hom)).trans ?_
  have h1 : j ≫ (u'.L.one ((𝟙_ (Over Y')).hom ≫ e'.hom)).1 =
      (u'.L.one (j ≫ (𝟙_ (Over Y')).hom ≫ e'.hom)).1 :=
    congrArg Subtype.val (u'.L.one_natural _ _ j rfl)
  refine Eq.trans ?_ h1.symm
  exact one_val_congr u'.L ((congrArg (· ≫ σ) (Category.id_comp e.hom)).trans
    (hj.trans (congrArg (j ≫ ·) (Category.id_comp e'.hom).symm)))

/-- A base-change morphism respects the multiplications of the transported group objects.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw` (field
`mul_natural`, checked against source); Mathlib `MonObj.ofRepresentableBy`. -/
theorem transport_mul_transition {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    {Y Y' : Scheme.{0}} (e : Y ≅ Spec (CommRingCat.of S)) (e' : Y' ≅ Spec (CommRingCat.of S'))
    {σ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of S')} {j : Y ⟶ Y'}
    {c : u.A ⟶ u'.A} (hc : IsLocalPullbackHom σ u' u c)
    (w : (u.f ≫ e.inv) ≫ j = c ≫ (u'.f ≫ e'.inv)) :
    letI := transportGrpObj u.L e
    letI := transportGrpObj u'.L e'
    (μ[Over.mk (u.f ≫ e.inv)]).left ≫ c =
      pullback.map _ _ _ _ c c j w w ≫ (μ[Over.mk (u'.f ≫ e'.inv)]).left := by
  obtain ⟨hpb, hmul, _, _⟩ := hc
  rw [transport_mul_left u.L e, transport_mul_left u'.L e']
  have hx : pullback.fst (u.f ≫ e.inv) (u.f ≫ e.inv) ≫ c =
      pullback.map _ _ _ _ c c j w w ≫ pullback.fst (u'.f ≫ e'.inv) (u'.f ≫ e'.inv) :=
    (pullback.lift_fst _ _ _).symm
  have hy : pullback.snd (u.f ≫ e.inv) (u.f ≫ e.inv) ≫ c =
      pullback.map _ _ _ _ c c j w w ≫ pullback.snd (u'.f ≫ e'.inv) (u'.f ≫ e'.inv) :=
    (pullback.lift_snd _ _ _).symm
  have ht : ((Over.mk (u.f ≫ e.inv) ⊗ Over.mk (u.f ≫ e.inv)).hom ≫ e.hom) ≫ σ =
      pullback.map _ _ _ _ c c j w w ≫
        ((Over.mk (u'.f ≫ e'.inv) ⊗ Over.mk (u'.f ≫ e'.inv)).hom ≫ e'.hom) := by
    change ((pullback.fst _ _ ≫ u.f ≫ e.inv) ≫ e.hom) ≫ σ =
      pullback.map _ _ _ _ c c j w w ≫ ((pullback.fst _ _ ≫ u'.f ≫ e'.inv) ≫ e'.hom)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hpb.w]
    simp only [← Category.assoc, hx]
  have hnat := congrArg Subtype.val (u'.L.mul_natural _ _ (pullback.map _ _ _ _ c c j w w) rfl
    (transportHomEquiv e' _ (fst (Over.mk (u'.f ≫ e'.inv)) (Over.mk (u'.f ≫ e'.inv))))
    (transportHomEquiv e' _ (snd (Over.mk (u'.f ≫ e'.inv)) (Over.mk (u'.f ≫ e'.inv)))))
  refine (hmul _ _ _).trans ?_
  refine Eq.trans (mul_val_congr u'.L ht _ _ _ _ ?_ ?_) hnat.symm
  · exact hx
  · exact hy

/-- `isoSpec` intertwines `Spec` of a restriction with the inclusion of affine opens.
Source: Mathlib `AlgebraicGeometry.IsAffineOpen.map_fromSpec` (checked against Mathlib source). -/
theorem isoSpec_hom_comp_specMap {M : Scheme.{0}} {U V : M.affineOpens} (h : U.1 ≤ V.1) :
    U.2.isoSpec.hom ≫ Spec.map (M.presheaf.map (homOfLE h).op) = M.homOfLE h ≫ V.2.isoSpec.hom := by
  rw [← cancel_mono V.2.isoSpec.inv, Category.assoc, specMap_comp_isoSpec_inv, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

section Data

variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
  {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
    PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}

/-- **The affine-local abelian data of the pieces** on `gluingData` (A2u-1's structure).
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw.grpObjOverMk`
and `AbelianSchemePropertyBundle` (checked against source); Stacks Project, Tag 01LH (relative
gluing; citation not checked against the text). -/
def affineLocalAbelianData (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    AffineLocalAbelianData M where
  glue := gluingData hn hQ hn' hM
  group U := transportGrpObj (piece hM U).val.L U.2.isoSpec
  commutative U := transport_isCommMonObj (piece hM U).val.L U.2.isoSpec (piece hM U).val.comm
  smooth U := of_comp_iso_inv (P := @Smooth) U.2.isoSpec (piece hM U).val.bundle.smooth
  proper U := of_comp_iso_inv (P := @IsProper) U.2.isoSpec (piece hM U).val.bundle.proper
  geometricallyIntegral U := of_comp_iso_inv (P := @GeometricallyIntegral) U.2.isoSpec
    (piece hM U).val.bundle.geometricallyIntegral_of_ring
  one_transition {U V} h := transport_one_transition U.2.isoSpec V.2.isoSpec
    (isoSpec_hom_comp_specMap (show U.1 ≤ V.1 from leOfHom h))
    (transition_spec hQ hM (show U.1 ≤ V.1 from leOfHom h))
  mul_transition {U V} h := transport_mul_transition U.2.isoSpec V.2.isoSpec
    (transition_spec hQ hM (show U.1 ≤ V.1 from leOfHom h))
    ((gluingData hn hQ hn' hM).natTrans.naturality h).symm

end Data

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
