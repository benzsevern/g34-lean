module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs

@[expose] public section

/-!
# Cartan–Leray in degree one for a local system (split S1–S3 of unit C9)

For `sheafH1_localSystem_equiv_groupCohomology_aux` (lem:gm, through DW1 Prop. 1.1 (i)), this module
states the three steps as general library statements; consumer of all three: the body of
`sheafH1_localSystem_equiv_groupCohomology_aux`
(`HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyProofs`), which is assembled from
them.

* S1, `sheafH1_equiv_H1_of_quotientCovering`: Cartan–Leray in degree one. For a quotient covering
  `p : E → B` by a group `G` and a rational local system `L` on `B` with `H¹(E, p^*L) = 0`, and a
  coefficient module `W` of `Gᵐᵒᵖ` identified with the global flat sections of `p^*L` (deck action
  on sections), `H¹(B, L) ≃+ H¹(Gᵐᵒᵖ, W)`, natural along morphisms of such coverings.
* S2, `flatSections_eval_deckSectionCoefficient`: on a simply connected covering, evaluation at a
  point `e₀` over `x₀` identifies the global flat sections of `p^*L` with `L_{x₀}`, the deck action
  with the monodromy along `π₁(B, x₀) ≃* (deck p)ᵐᵒᵖ`, and so `H¹((deck p)ᵐᵒᵖ, L_{x₀})` with
  `H¹(π₁(B, x₀), L_{x₀})`.
* S3, `deckH1_naturality_of_lift`: for `f : B' → B` between bases of simply connected coverings,
  a lift `fLift` of `f` with the induced map of deck groups turns the deck-group map on `H¹` into
  `monodromyH1Comap f x' γ`.

Implication from S1–S3 to the C9 statement, not claimed here: it is the body of the C9 `_aux`.
Not claimed: higher degrees of the Cartan–Leray spectral sequence; descent of sheaves along a
covering; the comparison map as a construction (it is an existential with naturality).
General topology and group cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- **S1, sub-step: the inflation map, exact at `H¹(B, L)`.** Let `p : E → B` be a quotient covering
map by a group `G`, `L` a rational local system on `B`, and `(ρ, φ)` a coefficient module of `Gᵐᵒᵖ`
identified with the global flat sections of `p^*L` (deck action on sections). There is an injective
homomorphism `κ : H¹(Gᵐᵒᵖ, W) →+ H¹(B, L)` whose image is the kernel of the pullback
`H¹(B, L) → H¹(E, p^*L)`, natural: for every other such datum over `B'`, every `fLift : E' → E` over
`f : B' → B` equivariant along `σ : G' →* G`, and every coefficient map `τ` that is pullback of
sections along `fLift`, there is such a `κ'` over `B'` with
`κ' ∘ groupCohomology.map σᵒᵖ τ = sheafH1Comap f ∘ κ`. No vanishing hypothesis on `E`. Consumer:
`sheafH1_equiv_H1_of_quotientCovering_aux` (S1, whose body is assembled from this statement: under
`H¹(E, p^*L) = 0` the kernel is everything, so `κ` is bijective). Source: Grothendieck, *Sur
quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2, Thm. 5.2.1 and its corollary
(the five-term exact sequence `0 → H¹(G, Γ(E, p^*F)) → H¹(B, F) → H¹(E, p^*F)^G → …` of the
Cartan–Leray spectral sequence, functorial in the covering; citation not checked against the text);
Brown, *Cohomology of Groups*, GTM 87 (1982), §VII.7, Eq. (7.2) (citation not checked against the
text). Paper silent; standard source: Grothendieck, Tôhoku 1957, §5.2, Thm 5.2.1; Brown, GTM 87,
VII.7 (7.2) (citation not checked against the text). -/
theorem sheafH1_inflation_exact (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    ∃ κ : groupCohomology.H1 (Rep.of ρ) →+ Sheaf.H.{0} L.toAbSheaf 1,
      Function.Injective κ ∧ (∀ c, L.sheafH1Comap p c = 0 ↔ c ∈ κ.range) ∧
      ∀ {B' E' G' W' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [Group G']
        [MulAction G' E'] [AddCommGroup W'] [Module ℚ W'] (f : C(B', B)) (p' : C(E', B'))
        (hp' : IsQuotientCoveringMap p' G') (ρ' : Representation ℚ G'ᵐᵒᵖ W')
        (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W'),
          (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ' →
        ∀ (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : G' →* G),
          (∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) →
        ∀ (τ : W →ₗ[ℚ] W') (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ),
          L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ →
        ∃ κ' : groupCohomology.H1 (Rep.of ρ') →+ Sheaf.H.{0} (L.pullback f).toAbSheaf 1,
          Function.Injective κ' ∧
            (∀ c, (L.pullback f).sheafH1Comap p' c = 0 ↔ c ∈ κ'.range) ∧
            ∀ z, κ' ((groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom z) =
              L.sheafH1Comap f (κ z) :=
  sheafH1_inflation_exact_aux L p hp ρ φ hφ

example (L : d1_LocalSystem B) {E : Type} [TopologicalSpace E] {G : Type} [Group G]
    [MulAction G E] (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    ∃ κ : groupCohomology.H1 (Rep.of ρ) →+ Sheaf.H.{0} L.toAbSheaf 1, Function.Injective κ :=
  (sheafH1_inflation_exact L p hp ρ φ hφ).elim fun κ h ↦ ⟨κ, h.1⟩

/-- **S1: Cartan–Leray in degree one.** Let `p : E → B` be a quotient covering map by a group `G` (a
covering space action), `L` a rational local system on `B` with `H¹(E, p^*L) = 0`, and `ρ` a
representation of `Gᵐᵒᵖ` on `W` with a linear isomorphism `φ` from the global flat sections of
`p^*L` that carries the deck action on sections to `ρ`. Then `H¹(B, L) ≃+ H¹(Gᵐᵒᵖ, W)`, and the
isomorphism is natural: for every other such datum over `B'` (local system `f^*L`), every map
`fLift : E' → E` over `f : B' → B` equivariant along `σ : G' →* G`, and every coefficient map `τ`
that is pullback of sections along `fLift`, there is an isomorphism for the datum over `B'` that
intertwines `sheafH1Comap f` with `groupCohomology.map σᵒᵖ τ`. Consumer:
`sheafH1_localSystem_equiv_groupCohomology_aux` (unit C9, step (b)+(c)). Source: Grothendieck, *Sur
quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2, Thm. 5.2.1 and its corollary
(the spectral sequence `Hᵖ(G, Hq(E, p^*F)) ⇒ H^{p+q}(B, F)` of a Galois covering, functorial in the
covering; degree one through its five-term exact sequence; citation not checked against the text);
Brown, *Cohomology of Groups*, GTM 87 (1982), §VII.7, Eq. (7.2) (citation not checked against the
text). Paper silent; standard source: Grothendieck, Tôhoku 1957, §5.2, Thm 5.2.1; Brown, GTM 87,
VII.7 (7.2) (citation not checked against the text). -/
theorem sheafH1_equiv_H1_of_quotientCovering (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    (hE : Subsingleton (Sheaf.H.{0} (L.pullback p).toAbSheaf 1))
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    ∃ e : Sheaf.H.{0} L.toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of ρ),
      ∀ {B' E' G' W' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [Group G']
        [MulAction G' E'] [AddCommGroup W'] [Module ℚ W'] (f : C(B', B)) (p' : C(E', B'))
        (hp' : IsQuotientCoveringMap p' G'),
        Subsingleton (Sheaf.H.{0} ((L.pullback f).pullback p').toAbSheaf 1) →
        ∀ (ρ' : Representation ℚ G'ᵐᵒᵖ W')
          (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W'),
          (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ' →
        ∀ (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : G' →* G),
          (∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) →
        ∀ (τ : W →ₗ[ℚ] W') (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ),
          L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ →
        ∃ e' : Sheaf.H.{0} (L.pullback f).toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of ρ'),
          ∀ c, e' (L.sheafH1Comap f c) =
            (groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom (e c) :=
  sheafH1_equiv_H1_of_quotientCovering_aux L p hp hE ρ φ hφ

example (L : d1_LocalSystem B) {E : Type} [TopologicalSpace E] {G : Type} [Group G]
    [MulAction G E] (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    (hE : Subsingleton (Sheaf.H.{0} (L.pullback p).toAbSheaf 1))
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    Nonempty (Sheaf.H.{0} L.toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of ρ)) :=
  (sheafH1_equiv_H1_of_quotientCovering L p hp hE ρ φ hφ).elim fun e _ ↦ ⟨e⟩

/-- **S2: coefficients.** On a simply connected, locally path-connected covering `p : E → B` of a
path-connected space, at a point `e₀` over `x₀`, evaluation at `e₀` (read in `L_{x₀}`) is a linear
isomorphism `φ` from the global flat sections of `p^*L` onto `L_{x₀}`; it carries the deck action on
sections to the monodromy of `L` along `π₁(B, x₀) ≃* (deck p)ᵐᵒᵖ` (`deckFiberMonodromy`); and the
induced map `H¹((deck p)ᵐᵒᵖ, L_{x₀}) → H¹(π₁(B, x₀), L_{x₀})` is bijective. Consumer:
`sheafH1_localSystem_equiv_groupCohomology_aux` (unit C9, coefficients of step (c)). Source: Brown,
*Cohomology of Groups*, GTM 87 (1982), §VII.7, (7.2) (the coefficient module `H⁰(E, p^*F)` of the
Cartan–Leray sequence; citation not checked against the text); Hatcher, *Algebraic Topology* (2002),
§1.3, Prop. 1.39 (deck group of the universal cover; citation not checked against the text);
`SimplyConnected.globalFlatSection_eval_bijective`, `DeckGroup.fundamentalGroupEquivDeck_smul`. -/
theorem flatSections_eval_deckSectionCoefficient (L : d1_LocalSystem B)
    [PathConnectedSpace B] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → B} (hp : IsCoveringMap p) {x₀ : B}
    (e₀ : p ⁻¹' {x₀}) :
    ∃ φ : (L.pullback ⟨p, hp.continuous⟩).flatSections ⊤ ≃ₗ[ℚ] L.fiber x₀,
      (∀ s, φ s = L.fiberEqTransport (e₀.2 : p e₀ = x₀) (s.1 ⟨e₀, trivial⟩)) ∧
      L.IsDeckSectionCoefficient ⟨p, hp.continuous⟩ (fun g x ↦ deck.proj_smul g x)
        (L.deckFiberMonodromy hp e₀) φ ∧
      Function.Bijective (L.deckH1ToMonodromyH1 hp e₀) :=
  flatSections_eval_deckSectionCoefficient_aux L hp e₀

example (L : d1_LocalSystem B) [PathConnectedSpace B] {E : Type} [TopologicalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → B} (hp : IsCoveringMap p)
    {x₀ : B} (e₀ : p ⁻¹' {x₀}) :
    Function.Bijective (L.deckH1ToMonodromyH1 hp e₀) :=
  (flatSections_eval_deckSectionCoefficient L hp e₀).elim fun _ h ↦ h.2.2

/-- **S3: naturality along lifts.** For `f : B' → B` between path-connected bases of simply
connected, locally path-connected coverings `p`, `p'`, points `e₀` over `x₀` and `e₀'` over `x'`, and
a path `γ` from `x₀` to `f x'`: there are a lift `fLift : E' → E` of `f` and a homomorphism
`σ : deck p' →* deck p` with `fLift ∘ g = σ g ∘ fLift`, such that transport along `γ` intertwines the
deck monodromies, is pullback of sections along `fLift` (for the evaluation isomorphisms `φ`, `φ'` of
S2), and turns `groupCohomology.map σᵒᵖ` on the deck side into `monodromyH1Comap f x' γ` on the `π₁`
side. Consumer: `sheafH1_localSystem_equiv_groupCohomology_aux` (unit C9, the naturality square).
Source: Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.33 (lifting criterion) and Prop. 1.39
(citation not checked against the text); Brown, *Cohomology of Groups*, GTM 87 (1982), §III.8 (maps
of pairs on group cohomology; conjugation acts trivially, Prop. III.8.3; citation not checked against
the text); Mathlib `IsCoveringMap.existsUnique_continuousMap_lifts`, `groupCohomology.map_comp`. -/
theorem deckH1_naturality_of_lift (L : d1_LocalSystem B) [PathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) {x₀ : B} (e₀ : p ⁻¹' {x₀})
    {B' E' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [PathConnectedSpace B']
    [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E']
    {p' : E' → B'} (hp' : IsCoveringMap p') (f : C(B', B)) {x' : B'} (e₀' : p' ⁻¹' {x'})
    (γ : Path x₀ (f x'))
    (φ : (L.pullback ⟨p, hp.continuous⟩).flatSections ⊤ ≃ₗ[ℚ] L.fiber x₀)
    (hφ : ∀ s, φ s = L.fiberEqTransport (e₀.2 : p e₀ = x₀) (s.1 ⟨e₀, trivial⟩))
    (φ' : ((L.pullback f).pullback ⟨p', hp'.continuous⟩).flatSections ⊤ ≃ₗ[ℚ]
      (L.pullback f).fiber x')
    (hφ' : ∀ s, φ' s = (L.pullback f).fiberEqTransport (e₀'.2 : p' e₀' = x')
      (s.1 ⟨e₀', trivial⟩)) :
    ∃ (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : deck p' →* deck p)
      (hτ : ∀ g : (deck p')ᵐᵒᵖ,
        (L.functor.map (basePointIso f x' γ).inv).hom ∘ₗ
            L.deckFiberMonodromy hp e₀ (MonoidHom.op σ g) =
          (L.pullback f).deckFiberMonodromy hp' e₀' g ∘ₗ
            (L.functor.map (basePointIso f x' γ).inv).hom),
      (∀ (g : deck p') (y : E'), fLift (g • y) = σ g • fLift y) ∧
      L.IsSectionPullbackCoefficient ⟨p, hp.continuous⟩ ⟨p', hp'.continuous⟩ f fLift hfLift φ φ'
        (L.functor.map (basePointIso f x' γ).inv).hom ∧
      ∀ z, (L.pullback f).deckH1ToMonodromyH1 hp' e₀'
          ((groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨_, hτ⟩) 1).hom z) =
        L.monodromyH1Comap f x' γ (L.deckH1ToMonodromyH1 hp e₀ z) :=
  deckH1_naturality_of_lift_aux L hp e₀ hp' f e₀' γ φ hφ φ' hφ'

example (L : d1_LocalSystem B) [PathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) {x₀ : B} (e₀ : p ⁻¹' {x₀})
    {B' E' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [PathConnectedSpace B']
    [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E']
    {p' : E' → B'} (hp' : IsCoveringMap p') (f : C(B', B)) {x' : B'} (e₀' : p' ⁻¹' {x'})
    (γ : Path x₀ (f x'))
    (φ : (L.pullback ⟨p, hp.continuous⟩).flatSections ⊤ ≃ₗ[ℚ] L.fiber x₀)
    (hφ : ∀ s, φ s = L.fiberEqTransport (e₀.2 : p e₀ = x₀) (s.1 ⟨e₀, trivial⟩))
    (φ' : ((L.pullback f).pullback ⟨p', hp'.continuous⟩).flatSections ⊤ ≃ₗ[ℚ]
      (L.pullback f).fiber x')
    (hφ' : ∀ s, φ' s = (L.pullback f).fiberEqTransport (e₀'.2 : p' e₀' = x')
      (s.1 ⟨e₀', trivial⟩)) :
    ∃ fLift : C(E', E), ∀ y, p (fLift y) = f (p' y) := by
  obtain ⟨fLift, hfLift, -⟩ := deckH1_naturality_of_lift L hp e₀ hp' f e₀' γ φ hφ φ' hφ'
  exact ⟨fLift, hfLift⟩

end d1_LocalSystem

end HodgeLean.Foundations.Program
