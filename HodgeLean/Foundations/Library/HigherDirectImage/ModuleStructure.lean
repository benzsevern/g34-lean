module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureProofs

/-!
# The deck action on `f_* M_X` as a ring action (unit C8b of the Leray chain C)

PAPER: weil-qsqrt3-v1.5.tex, §8.1, TeX l. 465 ("`𝒞 → B × ℙ¹` the pulled-back family of
`G`-covers") and Lemma `lem:gm`, TeX l. 466–470 (the `K[G]`-module `R¹a_*K`, whose `K[G]`-structure
is the deck action of the `G`-cover).
The paper does not spell out the action on sheaves; the standard reading is
`(g · s)(y) = s(g⁻¹ y)` on locally constant sections, with `K` acting on the coefficients.

For a continuous `f : X ⟶ Y`, an abelian group `M` and a group `G` acting on `X` by
homeomorphisms `deck g` over `f` (`f ∘ deck g = f`), this file states the three laws of the
endomorphisms `pushforwardConstEnd f d hd M` of `f_* M_X` (`s ↦ s ∘ d`) that make
`g ↦ pushforwardConstEnd f (deck g)⁻¹` a group action, and `K`-linear when `M = K`:

* `pushforwardConstEnd_eq_one`: `d = id` acts by `1`;
* `pushforwardConstEnd_mul`: `d₃ = d₂ ∘ d₁` acts by the product (in `End`, product = composition
  of functions);
* `pushforwardConstEnd_commute_scalar`: the action commutes with the scalar action of `K`.

It then defines, from these, the monoid morphism `pushforwardConstDeckHom` and the ring morphism
`pushforwardConstDeckRingHom : K[G] →+* End (f_* K_X)`, the `K[G]`-module structure that
`endModuleSheaf` turns into a sheaf of `K[G]`-modules.

Not claimed: anything about the G34 family (unit C8b's Program file instantiates this), or that
the action is the only one with these properties.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

/-- **The identity acts trivially.** If `d` is the identity of `X` (pointwise), the induced
endomorphism `s ↦ s ∘ d` of `f_* M_X` is `1`. Source: M. Kashiwara, P. Schapira, Sheaves on
Manifolds, Grundlehren 292 (1990), §2.3, Proposition 2.3.3 (functoriality of inverse images of
constant sheaves; citation not checked against the text); Mathlib
`CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem pushforwardConstEnd_eq_one {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ⟶ X)
    (hd : d ≫ f = f) (M : AddCommGrpCat.{0}) (h : ∀ x, d x = x) :
    pushforwardConstEnd f d hd M = 1 :=
  pushforwardConstEnd_eq_one_aux f d hd M h

/-- **Composition.** If `d₃ = d₂ ∘ d₁` (pointwise), then `s ↦ s ∘ d₃` is `s ↦ (s ∘ d₂) ∘ d₁`,
i.e. the product `E(d₁) * E(d₂)` in `End (f_* M_X)` (where `(u * v)(s) = u(v(s))`).
Source: M. Kashiwara, P. Schapira, Sheaves on Manifolds, Grundlehren 292 (1990), §2.3,
Proposition 2.3.3 (inverse images compose; citation not checked against the text); Mathlib
`CategoryTheory.Adjunction.homEquiv_naturality_left_symm`. -/
theorem pushforwardConstEnd_mul {X Y : TopCat.{0}} (f : X ⟶ Y) (d₁ d₂ d₃ : X ⟶ X)
    (h₁ : d₁ ≫ f = f) (h₂ : d₂ ≫ f = f) (h₃ : d₃ ≫ f = f) (M : AddCommGrpCat.{0})
    (h : ∀ x, d₃ x = d₂ (d₁ x)) :
    pushforwardConstEnd f d₃ h₃ M = pushforwardConstEnd f d₁ h₁ M * pushforwardConstEnd f d₂ h₂ M :=
  pushforwardConstEnd_mul_aux f d₁ d₂ d₃ h₁ h₂ h₃ M h

/-- **`K`-linearity.** The endomorphism `s ↦ s ∘ d` of `f_* K_X` commutes with multiplication by
`c ∈ K` on the coefficients. Source: M. Kashiwara, P. Schapira, Sheaves on Manifolds, Grundlehren
292 (1990), §2.3, Proposition 2.3.3 (naturality of the inverse image in the coefficients; citation
not checked against the text); Mathlib `CategoryTheory.Adjunction.homEquiv_naturality_right_symm`.
-/
theorem pushforwardConstEnd_commute_scalar {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ⟶ X)
    (hd : d ≫ f = f) (K : Type) [Ring K] (c : K) :
    Commute (pushforwardConstScalar f K c) (pushforwardConstEnd f d hd (AddCommGrpCat.of K)) :=
  pushforwardConstEnd_commute_scalar_aux f d hd K c

/-- The inverse of a homeomorphism over `f` is a map over `f`.
Source: `Homeomorph.apply_symm_apply`. -/
theorem homeomorph_symm_comp_eq {X Y : TopCat.{0}} (f : X ⟶ Y) (e : X ≃ₜ X)
    (he : ∀ x, f (e x) = f x) : TopCat.ofHom (e.symm : C(X, X)) ≫ f = f := by
  ext x
  have hx := he (e.symm x)
  rw [e.apply_symm_apply] at hx
  exact hx.symm

/-- The deck action on `f_* M_X` as a monoid morphism `G →* End (f_* M_X)`: `g` acts by
`s ↦ s ∘ (deck g)⁻¹`, for a family `deck` of homeomorphisms of `X` over `f` with
`deck (g h) = deck g ∘ deck h` and `deck 1 = id`.
PAPER: weil-qsqrt3-v1.5.tex l.465 (the `G`-covers) and lem:gm l.466–470.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, paragraph before Lemma `lem:gm`, TeX
l. 465, and Lemma `lem:gm`, TeX l. 466–470 (checked against source);
`pushforwardConstEnd_eq_one`, `pushforwardConstEnd_mul`. -/
def pushforwardConstDeckHom {X Y : TopCat.{0}} (f : X ⟶ Y) (M : AddCommGrpCat.{0}) {G : Type}
    [Group G] (deck : G → X ≃ₜ X) (hf : ∀ g x, f (deck g x) = f x)
    (hmul : ∀ g h x, deck (g * h) x = deck g (deck h x)) (hone : ∀ x, deck 1 x = x) :
    G →* End ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) where
  toFun g := pushforwardConstEnd f (TopCat.ofHom ((deck g).symm : C(X, X)))
    (homeomorph_symm_comp_eq f (deck g) (hf g)) M
  map_one' := pushforwardConstEnd_eq_one f _ _ M fun x =>
    (deck 1).symm_apply_eq.2 (hone x).symm
  map_mul' g h := pushforwardConstEnd_mul f _ _ _ _ _ _ M fun x =>
    (deck (g * h)).symm_apply_eq.2 (by rw [hmul]; simp)

/-- The `K[G]`-module structure of `f_* K_X`: `K` acts on the coefficients and `G` by the deck
action `pushforwardConstDeckHom`, combined by `MonoidAlgebra.liftNCRingHom`.
PAPER: weil-qsqrt3-v1.5.tex l.465 + lem:gm l.466–470 (the `K[G]`-structure is the `G`-cover deck
action).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, TeX l. 465–470 (checked against source);
J.-P. Serre, Linear Representations of Finite Groups, GTM 42 (1977), §6.1 (modules over the group
algebra; citation not checked against the text); Mathlib `MonoidAlgebra.liftNCRingHom`. -/
def pushforwardConstDeckRingHom {X Y : TopCat.{0}} (f : X ⟶ Y) (K : Type) [Ring K] {G : Type}
    [Group G] (deck : G → X ≃ₜ X) (hf : ∀ g x, f (deck g x) = f x)
    (hmul : ∀ g h x, deck (g * h) x = deck g (deck h x)) (hone : ∀ x, deck 1 x = x) :
    MonoidAlgebra K G →+* End ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of K))) :=
  MonoidAlgebra.liftNCRingHom (pushforwardConstScalar f K)
    (pushforwardConstDeckHom f (AddCommGrpCat.of K) deck hf hmul hone)
    (fun c g => pushforwardConstEnd_commute_scalar f (TopCat.ofHom ((deck g).symm : C(X, X)))
      (homeomorph_symm_comp_eq f (deck g) (hf g)) K c)

/-- The deck action of `g` is `s ↦ s ∘ (deck g)⁻¹` (`pushforwardConstEnd` at the inverse
homeomorphism).
Source: `pushforwardConstDeckHom` (definition). -/
theorem pushforwardConstDeckHom_apply {X Y : TopCat.{0}} (f : X ⟶ Y) (M : AddCommGrpCat.{0})
    {G : Type} [Group G] (deck : G → X ≃ₜ X) (hf : ∀ g x, f (deck g x) = f x)
    (hmul : ∀ g h x, deck (g * h) x = deck g (deck h x)) (hone : ∀ x, deck 1 x = x) (g : G) :
    pushforwardConstDeckHom f M deck hf hmul hone g =
      pushforwardConstEnd f (TopCat.ofHom ((deck g).symm : C(X, X)))
        (homeomorph_symm_comp_eq f (deck g) (hf g)) M :=
  rfl

/-- On a basis element `c · g` of `K[G]`, `pushforwardConstDeckRingHom` is the scalar `c` times the
deck action of `g`.
Source: Mathlib `MonoidAlgebra.liftNCRingHom_single`. -/
theorem pushforwardConstDeckRingHom_single {X Y : TopCat.{0}} (f : X ⟶ Y) (K : Type) [Ring K]
    {G : Type} [Group G] (deck : G → X ≃ₜ X) (hf : ∀ g x, f (deck g x) = f x)
    (hmul : ∀ g h x, deck (g * h) x = deck g (deck h x)) (hone : ∀ x, deck 1 x = x)
    (g : G) (c : K) :
    pushforwardConstDeckRingHom f K deck hf hmul hone (MonoidAlgebra.single g c) =
      pushforwardConstScalar f K c *
        pushforwardConstDeckHom f (AddCommGrpCat.of K) deck hf hmul hone g :=
  MonoidAlgebra.liftNCRingHom_single (pushforwardConstScalar f K)
    (pushforwardConstDeckHom f (AddCommGrpCat.of K) deck hf hmul hone) _ g c

end HodgeLean.Foundations.Library.HigherDirectImage
