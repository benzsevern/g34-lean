module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup

@[expose] public section

/-!
# Cartan–Leray in degree one for a local system: definitions (split of unit C9)

Definitions for the three split statements S1–S3 of the proof
`sheafH1_localSystem_equiv_groupCohomology_aux` of unit C9. For a covering `p : E → B` and a
rational local system `L` on `B`, the global flat sections of `p^*L` are the `ℚ`-module
`(L.pullback p).flatSections ⊤`; a section is a function `x ↦ s x ∈ L_{p x}` on `E`.

* `d1_LocalSystem.fiberEqTransport`: the identification `L_x → L_y` of fibres at equal points
  (`eqToHom` in the fundamental groupoid).
* `d1_LocalSystem.IsDeckSectionCoefficient`: a representation `ρ` of `Gᵐᵒᵖ` on `W` with a linear
  isomorphism `φ` from the global flat sections of `p^*L` is the deck action on sections:
  `φ⁻¹ (ρ gᵒᵖ (φ s))` is the section `x ↦ s (g • x)`. A right action of `G` on sections is a left
  action of `Gᵐᵒᵖ`; this is the coefficient module of the Cartan–Leray isomorphism (S1).
* `d1_LocalSystem.IsSectionPullbackCoefficient`: a linear map `τ` between two such coefficient
  modules is pullback of sections along a map `fLift : E' → E` over `f : B' → B`.
* `d1_LocalSystem.deckFiberMonodromy`: the monodromy representation on `L_{x₀}`, read as a
  representation of `(deck p)ᵐᵒᵖ` through `DeckGroup.fundamentalGroupEquivDeck` (S2).
* `d1_LocalSystem.deckH1ToMonodromyH1`: the induced map
  `H¹((deck p)ᵐᵒᵖ, L_{x₀}) → H¹(π₁(B, x₀), L_{x₀})` (`groupCohomology.map` along the
  isomorphism `π₁(B, x₀) ≃* (deck p)ᵐᵒᵖ`, identity on coefficients).

General topology and group cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- The identification of the fibres of `L` at two equal points: `L` applied to `eqToHom` in the
fundamental groupoid.
Source: Mathlib `CategoryTheory.eqToHom`; Deligne, *Équations différentielles à points singuliers
réguliers*, LNM 163 (1970), ch. I, §1 (local systems as functors on the fundamental groupoid;
citation not checked against the text). -/
def fiberEqTransport {x y : B} (h : x = y) : L.fiber x →ₗ[ℚ] L.fiber y :=
  (L.functor.map (eqToHom (congrArg FundamentalGroupoid.mk h))).hom

example {x : B} (v : L.fiber x) : L.fiberEqTransport (rfl : x = x) v = v := by
  rw [fiberEqTransport, eqToHom_refl, L.functor.map_id]
  rfl

/-- A representation `ρ` of `Gᵐᵒᵖ` on `W` together with a linear isomorphism `φ` from the global
flat sections of `p^*L` is the deck action on sections: for `g : G`, `φ⁻¹ (ρ gᵒᵖ (φ s))` is the
section `x ↦ s (g • x)` (read in `L_{p x}` through `p (g • x) = p x`).
Source: Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957),
§5.2 (the `G`-module `Γ(E, p^*F)` of a Galois covering; citation not checked against the text). -/
def IsDeckSectionCoefficient {E : Type} [TopologicalSpace E] {G : Type} [Group G]
    [MulAction G E] (p : C(E, B)) (hp : ∀ (g : G) (x : E), p (g • x) = p x)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W) : Prop :=
  ∀ (g : G) (s : (L.pullback p).flatSections ⊤) (x : E),
    (φ.symm (ρ (MulOpposite.op g) (φ s))).1 ⟨x, trivial⟩ =
      L.fiberEqTransport (hp g x) (s.1 ⟨g • x, trivial⟩)

/-- A linear map `τ : W → W'` between coefficient modules of global flat sections (of `p^*L` on `E`,
through `φ`, and of `p'^*(f^*L)` on `E'`, through `φ'`) is pullback of sections along
`fLift : E' → E` lying over `f : B' → B`: `φ'⁻¹ (τ (φ s))` is the section `y ↦ s (fLift y)`. Source:
Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2
(functoriality of the Cartan–Leray spectral sequence; citation not checked against the text). -/
def IsSectionPullbackCoefficient {E : Type} [TopologicalSpace E] {B' E' : Type}
    [TopologicalSpace B'] [TopologicalSpace E'] (p : C(E, B)) (p' : C(E', B')) (f : C(B', B))
    (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y))
    {W W' : Type} [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W') (τ : W →ₗ[ℚ] W') : Prop :=
  ∀ (s : (L.pullback p).flatSections ⊤) (y : E'),
    (φ'.symm (τ (φ s))).1 ⟨y, trivial⟩ = L.fiberEqTransport (hfLift y) (s.1 ⟨fLift y, trivial⟩)

/-- The monodromy representation on `L_{x₀}` read as a representation of the opposite of the deck
group of a simply connected covering, through `π₁(B, x₀) ≃* (deck p)ᵐᵒᵖ` at `e₀`. Source: Hatcher,
*Algebraic Topology* (2002), §1.3, Prop. 1.39 (citation not checked against the text);
`DeckGroup.fundamentalGroupEquivDeck`, `d1_LocalSystem.monodromy`. -/
def deckFiberMonodromy {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [PathConnectedSpace B] {p : E → B} (hp : IsCoveringMap p)
    {x₀ : B} (e₀ : p ⁻¹' {x₀}) : Representation ℚ (deck p)ᵐᵒᵖ (L.fiber x₀) :=
  (L.monodromy x₀).comp
    (HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck hp
      e₀).symm.toMonoidHom

/-- The map `H¹((deck p)ᵐᵒᵖ, L_{x₀}) → H¹(π₁(B, x₀), L_{x₀})` induced by
`π₁(B, x₀) ≃* (deck p)ᵐᵒᵖ`, identity on the coefficients.
Source: Mathlib `groupCohomology.map`; `DeckGroup.fundamentalGroupEquivDeck`. -/
def deckH1ToMonodromyH1 {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [PathConnectedSpace B] {p : E → B} (hp : IsCoveringMap p)
    {x₀ : B} (e₀ : p ⁻¹' {x₀}) :
    groupCohomology.H1 (Rep.of (L.deckFiberMonodromy hp e₀)) →+
      groupCohomology.H1 (Rep.of (L.monodromy x₀)) :=
  (groupCohomology.map
      (HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck hp
        e₀).toMonoidHom
      (Rep.ofHom
        { toLinearMap := LinearMap.id
          isIntertwining' := fun γ ↦ by
            ext v
            simp [deckFiberMonodromy] }) 1).hom.toAddMonoidHom

example {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace B] {p : E → B} (hp : IsCoveringMap p) {x₀ : B} (e₀ : p ⁻¹' {x₀}) :
    L.deckH1ToMonodromyH1 hp e₀ 0 = 0 := map_zero _

end d1_LocalSystem

end HodgeLean.Foundations.Program
