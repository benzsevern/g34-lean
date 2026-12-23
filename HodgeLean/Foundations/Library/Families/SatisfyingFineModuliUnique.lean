module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
public import Mathlib.AlgebraicGeometry.Gluing

@[expose] public section

/-! # A fine moduli scheme is unique up to a unique isomorphism over the base (Library)

* `hom_ext_of_specPoints`: two morphisms out of a scheme agree once they agree after every morphism
  from an affine scheme (the affine open cover).
* `exists_hom_of_specPoints`: maps on affine points that commute with `Spec.map` glue to a morphism
  (`Scheme.Cover.glueMorphisms` over the affine open cover).
* `PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso`: two fine moduli schemes of the same
  moduli problem over `Spec B` (stable under base change) are isomorphic over `Spec B`.
* `PolarisedAbelianScheme.Satisfying.IsFineModuli.prod_eq_of_thetaTypeLocally`: a fine moduli
  scheme of theta-type objects of type `δ` and degree `N + 1` forces `∏ δ = N + 1` (the object over
  the zero ring carries a frame `Fin (N + 1) ≃ ∏ ZMod (δ i)`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace HodgeLean.Foundations.Library.Families.FineModuliUnique

/-- Two morphisms out of a scheme agree once they agree after every morphism from an affine scheme.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.hom_ext` over `Scheme.affineCover` (checked against
Mathlib source). -/
theorem hom_ext_of_affinePoints {X Y : Scheme.{u}} (a b : X ⟶ Y)
    (h : ∀ (T : Scheme.{u}) [IsAffine T] (x : T ⟶ X), x ≫ a = x ≫ b) : a = b :=
  X.affineCover.hom_ext a b fun j ↦ h _ (X.affineCover.f j)

/-- Two morphisms out of a scheme agree once they agree after every morphism from a spectrum.
Source: `hom_ext_of_affinePoints` (this file) and Mathlib `AlgebraicGeometry.Scheme.isoSpec`
(checked against Mathlib source). -/
theorem hom_ext_of_specPoints {X Y : Scheme.{u}} (a b : X ⟶ Y)
    (h : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), x ≫ a = x ≫ b) : a = b :=
  hom_ext_of_affinePoints a b fun T _ x ↦ by
    have hx := congrArg (T.isoSpec.hom ≫ ·) (h _ (T.isoSpec.inv ≫ x))
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hx

/-- Maps on affine points that commute with morphisms of affine schemes glue to a morphism.
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.glueMorphisms` and `Scheme.Cover.ι_glueMorphisms`
(checked against Mathlib source); Grothendieck–Dieudonné, EGA I (1960), §0.4.5 and Prop. 3.2.1
(schemes as functors on rings; citation not checked against the text). -/
theorem exists_hom_of_affinePoints {X Y : Scheme.{u}}
    (Φ : ∀ (T : Scheme.{u}) [IsAffine T], (T ⟶ X) → (T ⟶ Y))
    (hΦ : ∀ (T T' : Scheme.{u}) [IsAffine T] [IsAffine T'] (y : T' ⟶ T) (x : T ⟶ X),
      Φ T' (y ≫ x) = y ≫ Φ T x) :
    ∃ F : X ⟶ Y, ∀ (T : Scheme.{u}) [IsAffine T] (x : T ⟶ X), x ≫ F = Φ T x := by
  have hf : ∀ i j, pullback.fst (X.affineCover.f i) (X.affineCover.f j) ≫ Φ _ (X.affineCover.f i) =
      pullback.snd (X.affineCover.f i) (X.affineCover.f j) ≫ Φ _ (X.affineCover.f j) := by
    intro i j
    refine hom_ext_of_affinePoints _ _ fun T _ z ↦ ?_
    calc z ≫ pullback.fst (X.affineCover.f i) (X.affineCover.f j) ≫ Φ _ (X.affineCover.f i)
        = (z ≫ pullback.fst (X.affineCover.f i) (X.affineCover.f j)) ≫ Φ _ (X.affineCover.f i) :=
          (Category.assoc _ _ _).symm
      _ = Φ T ((z ≫ pullback.fst (X.affineCover.f i) (X.affineCover.f j)) ≫ X.affineCover.f i) :=
          (hΦ _ T _ _).symm
      _ = Φ T ((z ≫ pullback.snd (X.affineCover.f i) (X.affineCover.f j)) ≫ X.affineCover.f j) :=
          congrArg (Φ T) (by rw [Category.assoc, Category.assoc, pullback.condition])
      _ = (z ≫ pullback.snd (X.affineCover.f i) (X.affineCover.f j)) ≫ Φ _ (X.affineCover.f j) :=
          hΦ _ T _ _
      _ = z ≫ pullback.snd (X.affineCover.f i) (X.affineCover.f j) ≫ Φ _ (X.affineCover.f j) :=
          Category.assoc _ _ _
  refine ⟨X.affineCover.glueMorphisms (fun i ↦ Φ _ (X.affineCover.f i)) hf, fun T _ x ↦ ?_⟩
  refine Scheme.Cover.hom_ext (X.affineCover.pullback₁ x) _ _ fun (j : X.affineCover.I₀) ↦ ?_
  change pullback.fst x (X.affineCover.f j) ≫ x ≫ _ = pullback.fst x (X.affineCover.f j) ≫ Φ T x
  refine hom_ext_of_affinePoints _ _ fun T' _ z ↦ ?_
  have hι := X.affineCover.ι_glueMorphisms (fun i ↦ Φ _ (X.affineCover.f i)) hf j
  calc z ≫ pullback.fst x (X.affineCover.f j) ≫ x ≫
        X.affineCover.glueMorphisms (fun i ↦ Φ _ (X.affineCover.f i)) hf
      = (z ≫ pullback.snd x (X.affineCover.f j)) ≫ X.affineCover.f j ≫
          X.affineCover.glueMorphisms (fun i ↦ Φ _ (X.affineCover.f i)) hf := by
        rw [Category.assoc, pullback.condition_assoc]
    _ = (z ≫ pullback.snd x (X.affineCover.f j)) ≫ Φ _ (X.affineCover.f j) := by rw [hι]
    _ = Φ T' ((z ≫ pullback.snd x (X.affineCover.f j)) ≫ X.affineCover.f j) := (hΦ _ _ _ _).symm
    _ = Φ T' ((z ≫ pullback.fst x (X.affineCover.f j)) ≫ x) :=
        congrArg (Φ T') (by rw [Category.assoc, Category.assoc, pullback.condition])
    _ = (z ≫ pullback.fst x (X.affineCover.f j)) ≫ Φ T x := hΦ _ _ _ _
    _ = z ≫ pullback.fst x (X.affineCover.f j) ≫ Φ T x := Category.assoc _ _ _

/-- Maps on the points with values in spectra that commute with `Spec.map` glue to a morphism.
Source: `exists_hom_of_affinePoints` (this file), Mathlib `Spec.map_surjective` and
`AlgebraicGeometry.Scheme.isoSpec` (checked against Mathlib source). -/
theorem exists_hom_of_specPoints {X Y : Scheme.{u}}
    (Φ : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y))
    (hΦ : ∀ (R R' : CommRingCat.{u}) (φ : R ⟶ R') (x : Spec R ⟶ X),
      Φ R' (Spec.map φ ≫ x) = Spec.map φ ≫ Φ R x) :
    ∃ F : X ⟶ Y, ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), x ≫ F = Φ R x := by
  have nat : ∀ (R R' : CommRingCat.{u}) (y : Spec R' ⟶ Spec R) (x : Spec R ⟶ X),
      Φ R' (y ≫ x) = y ≫ Φ R x := by
    intro R R' y x
    obtain ⟨φ, rfl⟩ := Spec.map_surjective y
    exact hΦ R R' φ x
  let Φa : ∀ (T : Scheme.{u}) [IsAffine T], (T ⟶ X) → (T ⟶ Y) :=
    fun T _ x ↦ T.isoSpec.hom ≫ Φ _ (T.isoSpec.inv ≫ x)
  have hΦa : ∀ (T T' : Scheme.{u}) [IsAffine T] [IsAffine T'] (y : T' ⟶ T) (x : T ⟶ X),
      Φa T' (y ≫ x) = y ≫ Φa T x := by
    intro T T' _ _ y x
    show T'.isoSpec.hom ≫ Φ _ (T'.isoSpec.inv ≫ y ≫ x) = y ≫ T.isoSpec.hom ≫ Φ _ (T.isoSpec.inv ≫ x)
    have hw : T'.isoSpec.inv ≫ y ≫ x = (T'.isoSpec.inv ≫ y ≫ T.isoSpec.hom) ≫ T.isoSpec.inv ≫ x := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hw, nat]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨F, hF⟩ := exists_hom_of_affinePoints Φa hΦa
  refine ⟨F, fun R x ↦ ?_⟩
  rw [hF]
  show (Spec R).isoSpec.hom ≫ Φ _ ((Spec R).isoSpec.inv ≫ x) = Φ R x
  rw [← nat, Iso.hom_inv_id_assoc]

/-- Two schemes with mutually inverse natural maps on affine points are isomorphic, compatibly with
the maps.
Source: `exists_hom_of_specPoints` and `hom_ext_of_specPoints` (this file); Grothendieck–Dieudonné,
EGA I (1960), §0.4.5 (citation not checked against the text). -/
theorem exists_iso_of_specPoints {X Y : Scheme.{u}}
    (Φ : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y))
    (Ψ : ∀ R : CommRingCat.{u}, (Spec R ⟶ Y) → (Spec R ⟶ X))
    (hΦ : ∀ (R R' : CommRingCat.{u}) (φ : R ⟶ R') (x : Spec R ⟶ X),
      Φ R' (Spec.map φ ≫ x) = Spec.map φ ≫ Φ R x)
    (hΨ : ∀ (R R' : CommRingCat.{u}) (φ : R ⟶ R') (y : Spec R ⟶ Y),
      Ψ R' (Spec.map φ ≫ y) = Spec.map φ ≫ Ψ R y)
    (hΨΦ : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), Ψ R (Φ R x) = x)
    (hΦΨ : ∀ (R : CommRingCat.{u}) (y : Spec R ⟶ Y), Φ R (Ψ R y) = y) :
    ∃ e : X ≅ Y, ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), x ≫ e.hom = Φ R x := by
  obtain ⟨F, hF⟩ := exists_hom_of_specPoints Φ hΦ
  obtain ⟨G, hG⟩ := exists_hom_of_specPoints Ψ hΨ
  refine ⟨⟨F, G, ?_, ?_⟩, hF⟩
  · refine hom_ext_of_specPoints _ _ fun R x ↦ ?_
    rw [← Category.assoc, hF, hG, hΨΦ, Category.comp_id]
  · refine hom_ext_of_specPoints _ _ fun R y ↦ ?_
    rw [← Category.assoc, hG, hF, hΦΨ, Category.comp_id]

end HodgeLean.Foundations.Library.Families.FineModuliUnique

namespace AlgebraicGeometry

open HodgeLean.Foundations.Library.Families.FineModuliUnique

/-- The point of a fine moduli scheme `M` attached to an object does not depend on the object chosen
among those with a given point: if `pt S s X` has underlying morphism `x`, the point of `M₀` attached
to `X` is the point of `M₀` attached to any object whose point in `M` is `x`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` fields `pt_iso`, `pt_surjective`, `pt_injective`
(checked against source). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.pt_eq_of_pt_eq {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    {B : Type} [CommRing B] {M M₀ : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of B)}
    {πM₀ : M₀ ⟶ Spec (CommRingCat.of B)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    {pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM₀}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hM₀ : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M₀ πM₀ pt₀)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (X X' : PolarisedAbelianScheme.Satisfying g d n Q S) (h : (pt S s X).1 = (pt S s X').1) :
    (pt₀ S s X).1 = (pt₀ S s X').1 :=
  congrArg Subtype.val (hM₀.pt_iso S s X X' (hM.pt_injective S s X X' (Subtype.ext h)))

/-- **Uniqueness of a fine moduli scheme.** Two fine moduli schemes of the same moduli problem over
`Spec B`, stable under base change, are isomorphic over `Spec B`. Source: Mumford, *Geometric
Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (a fine moduli scheme represents the moduli
functor, so is unique up to unique isomorphism; citation not checked against the text); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` and
`PolarisedAbelianScheme.exists_isPullback` (checked against source). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {B : Type} [CommRing B] {M M₀ : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of B)}
    {πM₀ : M₀ ⟶ Spec (CommRingCat.of B)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    {pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM₀}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (hM₀ : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M₀ πM₀ pt₀) :
    ∃ e : M ≅ M₀, e.hom ≫ πM₀ = πM := by
  -- the object attached to a point, and the transfer of points between the two moduli schemes
  have transfer : ∀ {Y Y₀ : Scheme.{0}} {πY : Y ⟶ Spec (CommRingCat.of B)}
      {πY₀ : Y₀ ⟶ Spec (CommRingCat.of B)}
      {q : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
        PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πY}
      {q₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
        PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πY₀},
      PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q Y πY q →
      PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q Y₀ πY₀ q₀ →
      ∃ Φ : ∀ R : CommRingCat.{0}, (Spec R ⟶ Y) → (Spec R ⟶ Y₀),
        (∀ (R : CommRingCat.{0}) (x : Spec R ⟶ Y), Φ R x ≫ πY₀ = x ≫ πY) ∧
        (∀ (R : CommRingCat.{0}) (s : Spec R ⟶ Spec (CommRingCat.of B))
          (X : PolarisedAbelianScheme.Satisfying g d n Q R), Φ R (q R s X).1 = (q₀ R s X).1) ∧
        (∀ (R R' : CommRingCat.{0}) (φ : R ⟶ R') (x : Spec R ⟶ Y),
          Φ R' (Spec.map φ ≫ x) = Spec.map φ ≫ Φ R x) := by
    intro Y Y₀ πY πY₀ q q₀ hY hY₀
    have hsurj : ∀ (R : CommRingCat.{0}) (x : Spec R ⟶ Y),
        ∃ X : PolarisedAbelianScheme.Satisfying g d n Q R, q R (x ≫ πY) X = ⟨x, rfl⟩ :=
      fun R x ↦ hY.pt_surjective R (x ≫ πY) ⟨x, rfl⟩
    let Φ : ∀ R : CommRingCat.{0}, (Spec R ⟶ Y) → (Spec R ⟶ Y₀) :=
      fun R x ↦ (q₀ R (x ≫ πY) (hsurj R x).choose).1
    have hΦ : ∀ (R : CommRingCat.{0}) (s : Spec R ⟶ Spec (CommRingCat.of B))
        (X : PolarisedAbelianScheme.Satisfying g d n Q R), Φ R (q R s X).1 = (q₀ R s X).1 := by
      intro R s X
      have key : ∀ (s₁ s₂ : Spec R ⟶ Spec (CommRingCat.of B)), s₁ = s₂ →
          ∀ X₁ X₂ : PolarisedAbelianScheme.Satisfying g d n Q R, (q R s₁ X₁).1 = (q R s₂ X₂).1 →
            (q₀ R s₁ X₁).1 = (q₀ R s₂ X₂).1 := by
        rintro s₁ s₂ rfl X₁ X₂ h
        exact pt_eq_of_pt_eq hY hY₀ R s₁ X₁ X₂ h
      exact key _ s (q R s X).2 _ X (congrArg Subtype.val (hsurj R (q R s X).1).choose_spec)
    refine ⟨Φ, fun R x ↦ (q₀ R (x ≫ πY) (hsurj R x).choose).2, hΦ, fun R R' φ x ↦ ?_⟩
    obtain ⟨u', hu'⟩ := PolarisedAbelianScheme.exists_isPullback φ.hom (hsurj R x).choose.val
    let X' : PolarisedAbelianScheme.Satisfying g d n Q R' :=
      ⟨u', hQ R R' φ.hom _ u' hu' (hsurj R x).choose.prop⟩
    have h1 := hY.pt_pullback R R' φ.hom (x ≫ πY) (Spec.map φ ≫ x ≫ πY) rfl
      (hsurj R x).choose X' hu'
    have h2 := hY₀.pt_pullback R R' φ.hom (x ≫ πY) (Spec.map φ ≫ x ≫ πY) rfl
      (hsurj R x).choose X' hu'
    rw [congrArg Subtype.val (hsurj R x).choose_spec] at h1
    calc Φ R' (Spec.map φ ≫ x) = Φ R' (q R' (Spec.map φ ≫ x ≫ πY) X').1 := congrArg (Φ R') h1.symm
      _ = (q₀ R' (Spec.map φ ≫ x ≫ πY) X').1 := hΦ R' _ X'
      _ = Spec.map φ ≫ Φ R x := h2
  obtain ⟨Φ, hΦπ, hΦq, hΦn⟩ := transfer hM hM₀
  obtain ⟨Ψ, hΨπ, hΨq, hΨn⟩ := transfer hM₀ hM
  have hΨΦ : ∀ (R : CommRingCat.{0}) (x : Spec R ⟶ M), Ψ R (Φ R x) = x := by
    intro R x
    obtain ⟨X, hX⟩ := hM.pt_surjective R (x ≫ πM) ⟨x, rfl⟩
    have h1 : Φ R x = (pt₀ R (x ≫ πM) X).1 :=
      (congrArg (Φ R) (congrArg Subtype.val hX).symm).trans (hΦq R _ X)
    rw [h1, hΨq]
    exact congrArg Subtype.val hX
  have hΦΨ : ∀ (R : CommRingCat.{0}) (y : Spec R ⟶ M₀), Φ R (Ψ R y) = y := by
    intro R y
    obtain ⟨X, hX⟩ := hM₀.pt_surjective R (y ≫ πM₀) ⟨y, rfl⟩
    have h1 : Ψ R y = (pt R (y ≫ πM₀) X).1 :=
      (congrArg (Ψ R) (congrArg Subtype.val hX).symm).trans (hΨq R _ X)
    rw [h1, hΦq]
    exact congrArg Subtype.val hX
  obtain ⟨e, he⟩ := exists_iso_of_specPoints Φ Ψ hΦn hΨn hΨΦ hΦΨ
  refine ⟨e, hom_ext_of_specPoints _ _ fun R x ↦ ?_⟩
  rw [← Category.assoc, he, hΦπ]

/-- The theta type of a fine moduli problem fixes the degree: `∏ δ = N + 1`. The empty scheme
`Spec 0` has a point of `M`, so an object over the zero ring; its theta type, tested at `ζ = 1`
(every element of the zero ring is a unit), gives a frame `Fin (N + 1) ≃ ∏ ZMod (δ i)`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.ThetaTypeLocally` and `IsFineModuli.pt_surjective` (checked against source);
Mathlib `AlgebraicGeometry.specPUnitIsInitial` (checked against Mathlib source). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.prod_eq_of_thetaTypeLocally {g N n : ℕ}
    (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] {B : Type} [CommRing B] {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of B)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    ∏ i, δ i = N + 1 := by
  obtain ⟨X, -⟩ := hM.pt_surjective PUnit.{1} (specPUnitIsInitial.to _)
    ⟨specPUnitIsInitial.to M, specPUnitIsInitial.hom_ext _ _⟩
  obtain ⟨R', _, _, -, -, X', e, -⟩ :=
    X.prop PUnit.{1} 1 (one_pow _) (fun _ _ _ ↦ isUnit_of_subsingleton _)
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_pi] at hcard
  simp only [ZMod.card] at hcard
  exact hcard.symm

end AlgebraicGeometry

end
