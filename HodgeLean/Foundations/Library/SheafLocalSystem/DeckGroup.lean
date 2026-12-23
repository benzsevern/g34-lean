module

public import HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# The deck group of a simply connected covering is the fundamental group (step (c) of unit C9)

For a covering map `p : E → B` with `E` simply connected and locally path-connected and `B`
path-connected, the deck transformation group `deck p` acts on `E` so that `p` is a quotient
covering map for it (`isQuotientCoveringMap_deck`): any two points of a fibre differ by a unique
deck transformation (lifting `p` through itself), and the action is properly discontinuous (a deck
transformation fixing a point is the identity, by uniqueness of lifts). Mathlib's
`IsQuotientCoveringMap.fundamentalGroupEquiv` then gives `π₁(B, x₀) ≃* (deck p)ᵐᵒᵖ`
(`fundamentalGroupEquivDeck`), for any covering, not only one presented as a quotient by a given
group action.

This is the deck-group half of step (c) of the route to `sheafH1_localSystem_equiv_groupCohomology`:
splittings of an extension on the contractible cover differ along deck transformations, and this
module identifies those with loop classes at the base point. General topology only; no G34 term.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- On a simply connected, locally path-connected covering space, two points of the same fibre
differ by a deck transformation: lift `p` through itself sending `e₂` to `e₁`, and back. Source:
Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.39 (a) (the deck group of a normal covering acts
transitively on fibres; a simply connected covering is normal; citation not checked against the
text); Mathlib `IsCoveringMap.existsUnique_continuousMap_lifts`, `IsCoveringMap.eq_of_comp_eq`. -/
theorem exists_deck_smul_eq [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {e₁ e₂ : E} (h : p e₁ = p e₂) :
    ∃ g : deck p, g • e₂ = e₁ := by
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₂ e₁ h
  obtain ⟨G, ⟨hG0, hGp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₁ e₂ h.symm
  have hFp' : p ∘ F = p := hFp
  have hGp' : p ∘ G = p := hGp
  have hFG : (F ∘ G : E → E) = id :=
    hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
      (by rw [← Function.comp_assoc, hFp', hGp']; rfl) e₁ (by simp [hG0, hF0])
  have hGF : (G ∘ F : E → E) = id :=
    hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
      (by rw [← Function.comp_assoc, hGp', hFp']; rfl) e₂ (by simp [hG0, hF0])
  let h : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := congrFun hGF
      right_inv := congrFun hFG
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨⟨h, hFp'⟩, hF0⟩

/-- A deck transformation of a covering of a preconnected space that fixes one point is the
identity. Source: Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.34 (unique lifting; citation
not checked against the text); Mathlib `IsCoveringMap.eq_of_comp_eq`. -/
theorem deck_eq_one_of_smul_eq [PreconnectedSpace E] (hp : IsCoveringMap p) (g : deck p)
    {e : E} (he : g • e = e) : g = 1 := by
  have h : ((g : E ≃ₜ E) : E → E) = id :=
    hp.eq_of_comp_eq (g : E ≃ₜ E).continuous continuous_id (deck.comp_eq g) e he
  exact Subtype.ext (Homeomorph.ext fun x ↦ congrFun h x)

/-- The deck group of a covering of a preconnected space acts properly discontinuously: on a
neighbourhood where `p` is injective, a deck transformation moving a point of it into it is the
identity. Source: Hatcher, *Algebraic Topology* (2002), §1.3, p. 72 (covering space actions;
citation not checked against the text); Mathlib `IsCoveringMap.isLocalHomeomorph`. -/
theorem deck_disjoint [PreconnectedSpace E] (hp : IsCoveringMap p) (e : E) :
    ∃ U ∈ nhds e, ∀ g : deck p, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  obtain ⟨φ, heφ, hφ⟩ := hp.isLocalHomeomorph e
  refine ⟨φ.source, φ.open_source.mem_nhds heφ, fun g ⟨_, ⟨u, hu, rfl⟩, hgu⟩ ↦ ?_⟩
  refine deck_eq_one_of_smul_eq hp g (φ.injOn hgu hu ?_)
  exact (congrFun hφ _).symm.trans ((deck.proj_smul g u).trans (congrFun hφ u))

/-- On a simply connected, locally path-connected covering space of a path-connected space, the
covering map is a quotient covering map for its deck group. Source: Hatcher, *Algebraic Topology*
(2002), §1.3, Prop. 1.40 (b) (for a covering space action, the quotient map is a normal covering;
here read in reverse; citation not checked against the text); Mathlib `IsQuotientCoveringMap`,
`IsCoveringMap.isQuotientMap`, `IsCoveringMap.comp_subtypeVal_pathComponent_surjective`. -/
theorem isQuotientCoveringMap_deck [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace B] (hp : IsCoveringMap p) : IsQuotientCoveringMap p (deck p) where
  toIsQuotientMap := hp.isQuotientMap fun b ↦
    have ⟨x, hx⟩ := hp.comp_subtypeVal_pathComponent_surjective (Classical.arbitrary E) b
    ⟨x.1, hx⟩
  apply_eq_iff_mem_orbit := ⟨fun h ↦ exists_deck_smul_eq hp h,
    by rintro ⟨g, rfl⟩; exact deck.proj_smul g _⟩
  disjoint := deck_disjoint hp

/-- **Deck group ≅ fundamental group.** For a covering `p : E → B` with `E` simply connected and
locally path-connected and `B` path-connected, a point `e₀` over `x₀` identifies `π₁(B, x₀)` with
the opposite of the deck group: `γ` goes to the deck transformation sending `e₀` to the endpoint of
the lift of `γ` at `e₀`. Source: Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.39 (b)
(`G(p̃) ≅ π₁(X, x₀)` for the universal cover; citation not checked against the text); Mathlib
`IsQuotientCoveringMap.fundamentalGroupEquiv`. -/
def fundamentalGroupEquivDeck [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace B] (hp : IsCoveringMap p) {x₀ : B} (e₀ : p ⁻¹' {x₀}) :
    FundamentalGroup B x₀ ≃* (deck p)ᵐᵒᵖ :=
  (isQuotientCoveringMap_deck hp).fundamentalGroupEquiv e₀

/-- The deck transformation attached to a loop class sends `e₀` to the endpoint of the lift.
Source: Mathlib `IsQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul`. -/
theorem fundamentalGroupEquivDeck_smul [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace B] (hp : IsCoveringMap p) {x₀ : B} (e₀ : p ⁻¹' {x₀})
    (γ : FundamentalGroup B x₀) :
    (fundamentalGroupEquivDeck hp e₀ γ).unop • (e₀ : E) = hp.monodromy γ.asHom e₀ :=
  (isQuotientCoveringMap_deck hp).unop_fundamentalGroupToMulOpposite_smul

/-- The same identification for a covering by a contractible space of a path-connected, locally
path-connected space (the hypotheses of `sheafH1_localSystem_equiv_groupCohomology`): the total
space is simply connected and, by `locallyPathConnectedSpace_of_isLocalHomeomorph`, locally
path-connected.
Source: `fundamentalGroupEquivDeck`; Mathlib `SimplyConnectedSpace.ofContractible`. -/
theorem nonempty_fundamentalGroupEquivDeck_of_contractible [ContractibleSpace E]
    [PathConnectedSpace B] [LocallyPathConnectedSpace B] (hp : IsCoveringMap p) (x₀ : B) :
    ∃ (e₀ : p ⁻¹' {x₀}) (φ : FundamentalGroup B x₀ ≃* (deck p)ᵐᵒᵖ),
      ∀ γ, (φ γ).unop • (e₀ : E) = hp.monodromy γ.asHom e₀ := by
  have := SimplyConnected.locallyPathConnectedSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  obtain ⟨e₀, he₀⟩ := (isQuotientCoveringMap_deck hp).surjective x₀
  exact ⟨⟨e₀, he₀⟩, fundamentalGroupEquivDeck hp ⟨e₀, he₀⟩,
    fundamentalGroupEquivDeck_smul hp ⟨e₀, he₀⟩⟩

end HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup
