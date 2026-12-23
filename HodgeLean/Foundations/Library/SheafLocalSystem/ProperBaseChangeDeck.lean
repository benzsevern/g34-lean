module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeNaturality
public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureDefs
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.PullbackMap

@[expose] public section

/-!
# The deck form of proper base change at a point, in choice-free derived form

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the deck action on `(R¹a_*K)_b = H¹(C_b; K)`).

Let `f : X ⟶ Y` be proper and separated, `d : X ≅ X` a homeomorphism over `Y`, `M` an abelian group and `y : Y`. The deck
endomorphism `deckEnd f d hd M hacyc q` of `R^q f_* M_X` is `R^q f_*` of `M_X ⟶ d_* M_X` followed by C6's comparison
`R^q f_*(d_* M_X) ≅ R^q(d ≫ f)_* M_X` and `d ≫ f = f`. Its restriction `d_y = fibreSelfMap d hd y` to the fibre acts on
`R^qΓ(f⁻¹(y), M)` by `derivedConstantPullback`: `M ⟶ (d_y)_* M` followed by F1's degenerate Leray isomorphism.

**Why the `Sheaf.H` deck form is not used.** `higherDirectImageStalkIsoSheafH` ends in `sheafHIsoRightDerivedSections`
at the fibre, whose last factor is one `Classical.choice` of a natural isomorphism `Ext^q(ℤ, -) ≅ R^qΓ(f⁻¹(y), -)` for
each fibre space, natural in the sheaf only. The `Sheaf.H` pullback `constantCohomologyPullback` is defined through
`Ext` and never passes through that choice. Precomposing the chosen isomorphism with an automorphism `θ` of the functor
`H^q(f⁻¹(y), -)` gives another admissible value of the choice, and the deck form can hold for both values only if `θ`
commutes with the pullback along `d_y` (`comm_of_two_isos`). For a fibre with two points swapped by `d_y` (`X = Bool`
over a point, `q = 0`), `θ = ±1` on the two points does not commute with the swap, so the `Sheaf.H` deck form does not
follow from the axioms.

**What is stated here instead.** The derived form `HigherDirectImageStalkDeckDerived` (F1's choice-free stalk
isomorphism `higherDirectImageStalkIso` and `derivedConstantPullback` on the fibre side), and the `Sheaf.H` form
`HigherDirectImageStalkDeckSheafH` in which the action on the fibre is read through the same chosen isomorphism as the
stalk; the two are equivalent (`higherDirectImageStalkDeckSheafH_iff_derived`). The `Sheaf.H` deck form with
`constantCohomologyPullback` is equivalent, given the derived form, to the chosen isomorphism intertwining
`constantCohomologyPullback` with `derivedConstantPullback` (`higherDirectImageStalkDeck_iff_of_derived`). The derived
form follows from the fibre-level identity `FibreDeckIdentity`
(`higherDirectImageStalkDeckDerived_of_fibreDeckIdentity`), which reads C6's comparison along `d` on the stalk at `y`;
that identity is a hypothesis.

Used in `actualStalkSingular_deck`, through the deck form. Scope: general sheaf theory on topological spaces,
abelian-group coefficients; no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeDeck

/-! ### The Lean half of the choice counterexample -/

section Choice

variable {𝒞 : Type*} [Category* 𝒞]

/-- **An identity through a chosen isomorphism that holds for two choices forces a commutation.** If
`s ≫ φ ≫ α⁻¹ = φ ≫ α⁻¹ ≫ T` holds for two isomorphisms `α, α' : H ≅ R`, then `T` commutes with the automorphism
`α ≫ α'⁻¹` of `H`. Applied to the deck form, with `α` the chosen `Sheaf.H G q ≅ R^qΓ(G)` at the fibre and
`α' = θ⁻¹ ≫ α`, it shows that the deck form can hold for both values of the choice only if `θ` commutes with the
pullback along `d_y`.
Source: Mathlib `CategoryTheory.cancel_epi`, `CategoryTheory.Iso.hom_inv_id_assoc`. -/
theorem comm_of_two_isos {A H R : 𝒞} (s : A ⟶ A) (φ : A ≅ R) (α α' : H ≅ R) (T : H ⟶ H)
    (h : s ≫ φ.hom ≫ α.inv = φ.hom ≫ α.inv ≫ T) (h' : s ≫ φ.hom ≫ α'.inv = φ.hom ≫ α'.inv ≫ T) :
    T ≫ (α.hom ≫ α'.inv) = (α.hom ≫ α'.inv) ≫ T := by
  have hs : s ≫ φ.hom = φ.hom ≫ α.inv ≫ T ≫ α.hom := by
    have := congrArg (· ≫ α.hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  have h₂ : φ.hom ≫ α.inv ≫ T ≫ α.hom ≫ α'.inv = φ.hom ≫ α'.inv ≫ T := by
    rw [← h', ← Category.assoc s, hs]
    simp only [Category.assoc]
  have h₃ := (cancel_epi φ.hom).1 h₂
  rw [Category.assoc, ← h₃, Iso.hom_inv_id_assoc]

/-- **Twisting a chosen isomorphism by an automorphism.** If `s ≫ (φ ≪≫ α⁻¹) = (φ ≪≫ α⁻¹) ≫ T` holds for `α` and for
`θ ≪≫ α`, then `T` commutes with `θ⁻¹`. The form of `comm_of_two_isos` used for the deck form through a chosen
isomorphism (`higherDirectImageStalkDeckThrough_twist_comm`).
Source: `comm_of_two_isos`; Mathlib `CategoryTheory.Iso.trans_inv`, `CategoryTheory.Iso.hom_inv_id_assoc`. -/
theorem twist_comm_of_two_isos {A H R : 𝒞} (s : A ⟶ A) (φ : A ≅ R) (α : H ≅ R) (θ : H ≅ H) (T : H ⟶ H)
    (h : s ≫ (φ ≪≫ α.symm).hom = (φ ≪≫ α.symm).hom ≫ T)
    (h' : s ≫ (φ ≪≫ (θ ≪≫ α).symm).hom = (φ ≪≫ (θ ≪≫ α).symm).hom ≫ T) :
    T ≫ θ.inv = θ.inv ≫ T := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h h'
  have hc := comm_of_two_isos s φ α (θ ≪≫ α) T h h'
  simpa only [Iso.trans_inv, Iso.hom_inv_id_assoc] using hc

/-- Cancelling an epimorphism and conjugating by an isomorphism: `φ ≫ D ≫ α⁻¹ = φ ≫ α⁻¹ ≫ T` exactly when
`α ≫ D = T ≫ α`.
Source: Mathlib `CategoryTheory.cancel_epi`, `CategoryTheory.Iso.comp_inv_eq`, `CategoryTheory.Iso.eq_inv_comp`. -/
theorem epi_comp_conj_iff {A H R : 𝒞} (φ : A ⟶ R) [Epi φ] (α : H ≅ R) (D : R ⟶ R) (T : H ⟶ H) :
    φ ≫ D ≫ α.inv = φ ≫ α.inv ≫ T ↔ α.hom ≫ D = T ≫ α.hom := by
  rw [cancel_epi, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]

end Choice

/-! ### Proper base change at a point, in derived form, is natural in the sheaf -/

section Naturality

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **F1's choice-free stalk isomorphism is natural in the sheaf.** For a closed separated map `f : X ⟶ Y` with
quasi-compact fibre over `y` and a morphism `u : F ⟶ F'` of abelian sheaves on `X`, F1's
`(R^q f_* F)_y ≅ R^qΓ(f⁻¹(y), F|_{f⁻¹(y)})` carries the stalk at `y` of `R^q f_*(u)` to `R^qΓ` of the restriction of
`u` to the fibre. This is `higherDirectImageStalkIsoSheafH_hom_naturality` without its last (chosen) factor.
Source: The Stacks Project (2026 online edition), Tag 09V5 (proper base change; checked against source in F1's port);
F1 `ProperBaseChange.higherDirectImageStalkIso`; `rightDerivedCompObjIso_hom_naturality`. -/
theorem higherDirectImageStalkIso_hom_naturality {X Y : TopCat.{u}} {f : X ⟶ Y} (y : Y)
    (hclosed : IsClosedMap (f.hom : X → Y)) (hcompact : IsCompact (ProperBaseChange.fiber f y))
    (hsep : IsSeparatedMap (f.hom : X → Y)) (q : ℕ)
    {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (u : F ⟶ F') :
    ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q ⋙
        Stacks.Topology.sheafStalkFunctor y).map u ≫
        (ProperBaseChange.higherDirectImageStalkIso y hclosed hcompact hsep q F').hom =
      (ProperBaseChange.higherDirectImageStalkIso y hclosed hcompact hsep q F).hom ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map u) := by
  unfold ProperBaseChange.higherDirectImageStalkIso
  exact ProperBaseChangeNaturality.trans_hom_naturality
    ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
      (F := Stacks.Topology.pushforwardSheafFunctor f) (Stacks.Topology.sheafStalkFunctor y) q).hom.naturality u)
    (ProperBaseChangeNaturality.trans_hom_naturality
      ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
        (ProperBaseChange.stalkIsoFiberSections y hclosed hcompact hsep) q).hom.naturality u)
      (ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality _ _ _ u _ _ q))

end Naturality

/-! ### The deck data -/

section Deck

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

set_option quotPrecheck false in
/-- The constant sheaf functor on a topological space. -/
local notation "c(" X ")" => constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

/-- The restriction `d_y` of a self-map `d` of `X` over `Y` to the fibre over `y`.
Source: Mathlib `Continuous.subtype_mk`, `ConcreteCategory.congr_hom`. -/
def fibreSelfMap {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ⟶ X) (hd : d ≫ f = f) (y : Y) :
    TopCat.of (ProperBaseChange.fiber f y) ⟶ TopCat.of (ProperBaseChange.fiber f y) :=
  TopCat.ofHom ⟨fun x ↦ ⟨d x, (ConcreteCategory.congr_hom hd x.1).trans x.2⟩,
    (d.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The pushforward along `fibreSelfMap d hd y` is additive.
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance fibreSelfMap_pushforward_additive {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ⟶ X) (hd : d ≫ f = f) (y : Y) :
    (Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d hd y)).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- C6's comparison along a homeomorphism `d` of `X` over `Y`, read as a map `R^q f_*(d_* M_X) ⟶ R^q f_* M_X`:
the inverse of `R^q(d ≫ f)_* M_X ≅ R^q f_*(d_* M_X)`, then `d ≫ f = f`.
Source: C6 `HigherDirectImage.higherDirectImage_comp_iso_of_acyclic`. -/
def deckComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (q : ℕ) :
    ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj
        ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj (c(X).obj M)) ⟶
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj (c(X).obj M) :=
  (HodgeLean.Foundations.Library.HigherDirectImage.higherDirectImage_comp_iso_of_acyclic d.hom f _ hacyc q).inv ≫
    eqToHom (by rw [hd])

/-- The automorphism of `R^q f_* M_X` induced by a homeomorphism `d` of `X` over `Y`: `R^q f_*` of
`constantPushforwardMap d M : M_X ⟶ d_* M_X`, then `deckComparison`.
Source: C8 `HigherDirectImage.constantPushforwardMap`; C6 `HigherDirectImage.higherDirectImage_comp_iso_of_acyclic`. -/
def deckEnd {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (q : ℕ) :
    ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj (c(X).obj M) ⟶
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj (c(X).obj M) :=
  ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).map
      (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M) ≫
    deckComparison f d hd M hacyc q

/-- **The pullback along a self-map on derived global sections with constant coefficients**, choice-free:
`R^qΓ(Z, M_Z) ⟶ R^qΓ(Z, e_* M_Z) ≅ R^qΓ(Z, M_Z)`, the map induced by `constantPushforwardMap e M` followed by the
inverse of F1's degenerate Leray isomorphism along `e` (which needs `R^p e_* M_Z = 0` for `p > 0`, as for a
homeomorphism). Source: The Stacks Project (2026 online edition), Tag 01F4 (degenerate Leray; citation not
checked against the text); F1 `ProperBaseChange.rightDerivedSectionsIsoOfIsZero`; C8
`HigherDirectImage.constantPushforwardMap`. -/
def derivedConstantPullback {Z : TopCat.{0}} (e : Z ⟶ Z) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived p).obj
      (c(Z).obj M))) (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor Z).rightDerived q).obj (c(Z).obj M) ⟶
      ((Stacks.Topology.sectionsFunctor Z).rightDerived q).obj (c(Z).obj M) :=
  ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map
      (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e M) ≫
    (ProperBaseChange.rightDerivedSectionsIsoOfIsZero e _ hacyc q).inv

/-- `d_y` acting on `R^qΓ(f⁻¹(y), M_X|_{f⁻¹(y)})`: `derivedConstantPullback` at `fibreSelfMap d hd y`, read through
`M_X|_{f⁻¹(y)} ≅ M_{f⁻¹(y)}`.
Source: `derivedConstantPullback`; ported `TopCat.SheafCohomology.constantSheafIsoPullback`. -/
def fibreDerivedPullback {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ⟶ X) (hd : d ≫ f = f) (M : AddCommGrpCat.{0})
    (y : Y) (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) ⟶
      ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) :=
  ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
      ((TopCat.SheafCohomology.constantSheafIsoPullback
        (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app M) ≫
    derivedConstantPullback (fibreSelfMap d hd y) M hacycy q ≫
    ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
      ((TopCat.SheafCohomology.constantSheafIsoPullback
        (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M)

/-! ### The three deck forms -/

/-- **G3b-1 (deck form), choice-free derived form.** The stalk at `y` of `deckEnd` is, through F1's stalk isomorphism
`(R^q f_* M_X)_y ≅ R^qΓ(f⁻¹(y), M_X|_{f⁻¹(y)})`, the pullback `fibreDerivedPullback` along `d_y`.
Source: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the deck action on `(R¹a_*K)_b = H¹(C_b; K)`); The Stacks Project
(2026 online edition), Tag 09V5 (proper base change; checked against source in F1's port). -/
def HigherDirectImageStalkDeckDerived {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d.hom hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ) : Prop :=
  (Stacks.Topology.sheafStalkFunctor y).map (deckEnd f d hd M hacyc q) ≫
      (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
        (hf.isCompact_preimage isCompact_singleton) hsep q (c(X).obj M)).hom =
    (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
        (hf.isCompact_preimage isCompact_singleton) hsep q (c(X).obj M)).hom ≫
      fibreDerivedPullback d.hom hd M y hacycy q

/-- **G3b-1 (deck form), `Sheaf.H` form through one chosen isomorphism.** As `HigherDirectImageStalkDeckDerived`, with
F1's `Sheaf.H` stalk isomorphism and the action on `H^q(f⁻¹(y), M_X|_{f⁻¹(y)})` read through the same chosen
`Sheaf.H ≅ R^qΓ` (`sheafHIsoRightDerivedSections` at the fibre) that F1's isomorphism ends in.
Source: weil-qsqrt3-v1.5.tex lem:gm l.466-473; The Stacks Project (2026 online edition), Tag 09V5 (checked against
source in F1's port). -/
def HigherDirectImageStalkDeckSheafH {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d.hom hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ) : Prop :=
  (Stacks.Topology.sheafStalkFunctor y).map (deckEnd f d hd M hacyc q) ≫
      (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q (c(X).obj M)).hom =
    (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q (c(X).obj M)).hom ≫
      (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (ProperBaseChange.fiber f y))
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q).hom ≫
      fibreDerivedPullback d.hom hd M y hacycy q ≫
      (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (ProperBaseChange.fiber f y))
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q).inv

/-- The deck form, with `constantCohomologyPullback` on the fibre
side. It is not a consequence of the axioms (see the module docstring and `comm_of_two_isos`); it is stated here only
to record, in `higherDirectImageStalkDeck_iff_of_derived`, where the per-fibre choice enters.
Source: weil-qsqrt3-v1.5.tex lem:gm l.466-473; ported `TopCat.SheafCohomology.constantCohomologyPullback`. -/
def HigherDirectImageStalkDeck {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y) (q : ℕ) : Prop :=
  (Stacks.Topology.sheafStalkFunctor y).map (deckEnd f d hd M hacyc q) ≫
      (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q (c(X).obj M)).hom =
    (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q (c(X).obj M)).hom ≫
      (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app M) ≫
      AddCommGrpCat.ofHom (TopCat.SheafCohomology.constantCohomologyPullback (fibreSelfMap d.hom hd y) M q) ≫
      (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M)

/-- The `Ext`-defined action of `d_y` on `H^q(f⁻¹(y), M_X|_{f⁻¹(y)})`, the fibre side of the deck form:
`constantCohomologyPullback` along `d_y`, read through `κ : M_X|_{f⁻¹(y)} ≅ M_{f⁻¹(y)}` (`constantSheafIsoPullback` of
the fibre inclusion). It does not pass through any chosen `Sheaf.H ≅ R^qΓ`. Source: ported
`TopCat.SheafCohomology.constantCohomologyPullback` and `constantSheafIsoPullback` (`PullbackMap.lean:135`, `:301`). -/
def fibreExtPullback {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ⟶ X) (hd : d ≫ f = f) (M : AddCommGrpCat.{0}) (y : Y)
    (q : ℕ) :=
  (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
      ((TopCat.SheafCohomology.constantSheafIsoPullback
        (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app M) ≫
    AddCommGrpCat.ofHom (TopCat.SheafCohomology.constantCohomologyPullback (fibreSelfMap d hd y) M q) ≫
    (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
      ((TopCat.SheafCohomology.constantSheafIsoPullback
        (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M)

/-- **The deck form through an arbitrary isomorphism `α : Sheaf.H ≅ R^qΓ` at the fibre**: the deck form
with the chosen `sheafHIsoRightDerivedSections` at the fibre (the last factor of `higherDirectImageStalkIsoSheafH`)
replaced by `α`. The deck form is the instance at the chosen isomorphism (`higherDirectImageStalkDeck_iff_through`), and
two values of `α` that differ by an automorphism not commuting with `fibreExtPullback` cannot both satisfy it
(`not_higherDirectImageStalkDeckThrough_twist`).
Source: weil-qsqrt3-v1.5.tex lem:gm l.466-473; F1 `ProperBaseChange.higherDirectImageStalkIsoSheafH`. -/
def HigherDirectImageStalkDeckThrough
    {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y) (q : ℕ)
    (α : AddCommGrpCat.of (Sheaf.H.{0}
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q) ≅
      ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M))) : Prop :=
  (Stacks.Topology.sheafStalkFunctor y).map (deckEnd f d hd M hacyc q) ≫
      (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
        (hf.isCompact_preimage isCompact_singleton) hsep q (c(X).obj M) ≪≫ α.symm).hom =
    (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
        (hf.isCompact_preimage isCompact_singleton) hsep q (c(X).obj M) ≪≫ α.symm).hom ≫
      fibreExtPullback d.hom hd M y q

/-- **The fibre-level identity (G3b-1b, derived form).** C6's comparison along `d`, read on the stalk at `y` through
F1's stalk isomorphisms at `d_* M_X` and `M_X` and precomposed with `R^qΓ` of the restriction of
`constantPushforwardMap d M`, is the pullback `fibreDerivedPullback` along `d_y`. Source: The Stacks Project (2026
online edition), Tag 015M (the comparison of a composite of derived functors; citation not checked against the text)
and Tag 09V5 (checked against source in F1's port). -/
def FibreDeckIdentity {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d.hom hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ) : Prop :=
  ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).map
        (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M)) ≫
      (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
        (hf.isCompact_preimage isCompact_singleton) hsep q
        ((Stacks.Topology.pushforwardSheafFunctor d.hom).obj (c(X).obj M))).inv ≫
      (Stacks.Topology.sheafStalkFunctor y).map (deckComparison f d hd M hacyc q) ≫
      (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
        (hf.isCompact_preimage isCompact_singleton) hsep q (c(X).obj M)).hom =
    fibreDerivedPullback d.hom hd M y hacycy q

/-! ### Relations between the deck forms -/

/-- **The `Sheaf.H` form through one chosen isomorphism is the derived form**: the chosen isomorphism at the fibre
enters both sides and cancels.
Source: F1 `ProperBaseChange.higherDirectImageStalkIsoSheafH` (defined as `higherDirectImageStalkIso` followed by
the inverse of `sheafHIsoRightDerivedSections`); Mathlib `CategoryTheory.cancel_mono`. -/
theorem higherDirectImageStalkDeckSheafH_iff_derived {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d.hom hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ) :
    HigherDirectImageStalkDeckSheafH hf hsep d hd M hacyc y hacycy q ↔
      HigherDirectImageStalkDeckDerived hf hsep d hd M hacyc y hacycy q := by
  unfold HigherDirectImageStalkDeckSheafH HigherDirectImageStalkDeckDerived
    ProperBaseChange.higherDirectImageStalkIsoSheafH
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [← Category.assoc]
  exact cancel_mono _

/-- **Where the per-fibre choice enters.** Given the derived form, the deck form (with
`constantCohomologyPullback`) holds exactly when the chosen `Sheaf.H ≅ R^qΓ` at the fibre intertwines the `Ext`-defined
pullback along `d_y` with the derived one, `fibreDerivedPullback`.
Source: F1 `ProperBaseChange.higherDirectImageStalkIsoSheafH`; `epi_comp_conj_iff`. -/
theorem higherDirectImageStalkDeck_iff_of_derived {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d.hom hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ)
    (hder : HigherDirectImageStalkDeckDerived hf hsep d hd M hacyc y hacycy q) :
    HigherDirectImageStalkDeck hf hsep d hd M hacyc y q ↔
      (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (ProperBaseChange.fiber f y))
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q).hom ≫
          fibreDerivedPullback d.hom hd M y hacycy q =
        ((Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
          ((TopCat.SheafCohomology.constantSheafIsoPullback
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app M) ≫
        AddCommGrpCat.ofHom (TopCat.SheafCohomology.constantCohomologyPullback (fibreSelfMap d.hom hd y) M q) ≫
        (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) q).map
          ((TopCat.SheafCohomology.constantSheafIsoPullback
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app M)) ≫
        (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (ProperBaseChange.fiber f y))
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q).hom := by
  unfold HigherDirectImageStalkDeckDerived at hder
  unfold HigherDirectImageStalkDeck ProperBaseChange.higherDirectImageStalkIsoSheafH
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc ((Stacks.Topology.sheafStalkFunctor y).map (deckEnd f d hd M hacyc q)), hder,
    Category.assoc]
  exact epi_comp_conj_iff _ _ _ _

/-- **The deck form is its form through the chosen isomorphism**: unfolding `higherDirectImageStalkIsoSheafH`,
whose last factor is the chosen `sheafHIsoRightDerivedSections` at the fibre. Source: F1
`ProperBaseChange.higherDirectImageStalkIsoSheafH`. -/
theorem higherDirectImageStalkDeck_iff_through
    {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y) (q : ℕ) :
    HigherDirectImageStalkDeck hf hsep d hd M hacyc y q ↔
      HigherDirectImageStalkDeckThrough hf hsep d hd M hacyc y q
        (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (ProperBaseChange.fiber f y))
          ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q) :=
  Iff.rfl

/-- **Changing the chosen isomorphism by an automorphism changes the deck form.** If the deck form holds through `α`
and through `θ ≪≫ α` for an automorphism `θ` of `H^q(f⁻¹(y), M_X|_{f⁻¹(y)})`, then `θ` commutes with the `Ext`-defined
action `fibreExtPullback`. This is `twist_comm_of_two_isos` at F1's types.
Source: `twist_comm_of_two_isos`. -/
theorem higherDirectImageStalkDeckThrough_twist_comm
    {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y) (q : ℕ)
    (α : AddCommGrpCat.of (Sheaf.H.{0}
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q) ≅
      ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)))
    (θ : AddCommGrpCat.of (Sheaf.H.{0}
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q) ≅
      AddCommGrpCat.of (Sheaf.H.{0}
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q))
    (h : HigherDirectImageStalkDeckThrough hf hsep d hd M hacyc y q α)
    (h' : HigherDirectImageStalkDeckThrough hf hsep d hd M hacyc y q (θ ≪≫ α)) :
    fibreExtPullback d.hom hd M y q ≫ θ.inv = θ.inv ≫ fibreExtPullback d.hom hd M y q := by
  unfold HigherDirectImageStalkDeckThrough at h h'
  exact twist_comm_of_two_isos _ _ α θ _ h h'

/-- **The per-fibre choice, negated at one fibre (Lean half at F1's types).** If the deck form holds through the chosen
isomorphism (that is, `HigherDirectImageStalkDeck`), then it fails through every other isomorphism of the same type
obtained by an automorphism `θ` that does not commute with `fibreExtPullback`. Such a `θ ≪≫ α` is an equally admissible
value of the `Classical.choice` inside `sheafHIsoRightDerivedSections`; for `X = Bool` over a point, `d` the swap and
`q = 0`, the sign change `(1, -1)` is one. Source: `higherDirectImageStalkDeck_iff_through`,
`higherDirectImageStalkDeckThrough_twist_comm`. -/
theorem not_higherDirectImageStalkDeckThrough_twist
    {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y) (q : ℕ)
    (θ : AddCommGrpCat.of (Sheaf.H.{0}
      ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q) ≅
      AddCommGrpCat.of (Sheaf.H.{0}
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q))
    (hθ : fibreExtPullback d.hom hd M y q ≫ θ.inv ≠ θ.inv ≫ fibreExtPullback d.hom hd M y q)
    (hdeck : HigherDirectImageStalkDeck hf hsep d hd M hacyc y q) :
    ¬ HigherDirectImageStalkDeckThrough hf hsep d hd M hacyc y q
      (θ ≪≫ ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of (ProperBaseChange.fiber f y))
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj (c(X).obj M)) q) := fun h' ↦
  hθ (higherDirectImageStalkDeckThrough_twist_comm hf hsep d hd M hacyc y q _ θ
    ((higherDirectImageStalkDeck_iff_through hf hsep d hd M hacyc y q).1 hdeck) h')

/-- **The derived deck form follows from the fibre-level identity**, by the naturality of the stalk isomorphism at
`u = constantPushforwardMap d M` (`higherDirectImageStalkIso_hom_naturality`).
Source: `higherDirectImageStalkIso_hom_naturality`; Mathlib `CategoryTheory.Iso.hom_inv_id_assoc`. -/
theorem higherDirectImageStalkDeckDerived_of_fibreDeckIdentity {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      (c(X).obj M))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (fibreSelfMap d.hom hd y)).rightDerived p).obj
        (c(TopCat.of (ProperBaseChange.fiber f y)).obj M))) (q : ℕ)
    (h : FibreDeckIdentity hf hsep d hd M hacyc y hacycy q) :
    HigherDirectImageStalkDeckDerived hf hsep d hd M hacyc y hacycy q := by
  unfold FibreDeckIdentity at h
  unfold HigherDirectImageStalkDeckDerived deckEnd
  rw [← h, Functor.map_comp, Category.assoc]
  have hnat := higherDirectImageStalkIso_hom_naturality y hf.isClosedMap
    (hf.isCompact_preimage isCompact_singleton) hsep q
    (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap d.hom M)
  rw [← Category.assoc (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
    (hf.isCompact_preimage isCompact_singleton) hsep q (c(X).obj M)).hom, ← hnat]
  simp only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_assoc]

end Deck

end HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeDeck
