module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleSequence

@[expose] public section

/-!
# The inflation map of a quotient covering on first sheaf cohomology (open piece of unit C9)

The one construction the Cartan–Leray split of unit C9 still needs: for a quotient covering
`p : E → B` by a group `G` and a rational local system `L` on `B`, with coefficient module
`W ≅ Γ(E, p^*L)` carrying the deck action, an injective map `H¹(Gᵐᵒᵖ, W) → H¹(B, L)` onto the kernel
of pullback to `E`, natural in morphisms of quotient coverings.

Grothendieck's construction (torsors): a 1-cocycle `c` of `Gᵐᵒᵖ` in `W` twists the deck action on
the sheaf of local sections of `p^*L` by `c`, and the twisted invariants form an extension
`0 → L → M_c → ℤ_B → 0` on `B` whose class is the image of `c`; its pullback to `E` splits by the
tautological section, and conversely a splitting of the pullback of an extension, moved by the
deck group, is a 1-cocycle. Mathlib does not build this extension:
`Sheaf.H` is `Ext¹` from the constant sheaf in the derived category, with
`ShortComplex.ShortExact.extClass` and its naturality, but neither the Yoneda description of
`Ext¹` (every class is an `extClass`) nor sheaves from equivariant sections are available.

General topology, sheaf cohomology and group cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayInflation

open HodgeLean.Foundations.Program

/-- **Inflation on `H¹` for a quotient covering.** Let `p : E → B` be a quotient covering map by a
group `G`, `L` a rational local system on `B`, and `ρ` a representation of `Gᵐᵒᵖ` on `W` with
`φ : Γ(E, p^*L) ≃ W` the deck action on global flat sections. There is an injective additive map
`κ : H¹(Gᵐᵒᵖ, W) → H¹(B, L)` whose image is the kernel of pullback `H¹(B, L) → H¹(E, p^*L)`, natural
against every morphism of such data (a map `f : B' → B`, a quotient covering `p' : E' → B'` by `G'`,
a lift `fLift : E' → E` equivariant along `σ : G' →* G`, and the induced pullback of sections
`τ : W → W'`). Source: Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9
(1957), §5.2, Cor. 2 of Thm. 5.2.1 (the exact sequence
`0 → H¹(G, Γ(E, p^*F)) → H¹(B, F) → H¹(E, p^*F)^G` of a Galois covering, and its functoriality;
citation not checked against the text); Hochschild–Serre, *Cohomology of group extensions*, Trans.
AMS 74 (1953), §III, Thm. 2 (the inflation–restriction exact sequence, the group-theoretic model;
citation not checked against the text). -/
theorem quotientCovering_sheafH1_inflation_aux {B : Type} [TopologicalSpace B]
    (L : d1_LocalSystem B)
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
              L.sheafH1Comap f (κ z) := by
  have hS := CoveringCocycle.coboundarySequence_shortExact L p hp
  refine ⟨CoveringCocycle.inflation hφ hS, CoveringCocycle.inflation_injective hφ hS,
    CoveringCocycle.sheafH1Comap_eq_zero_iff_mem_range_inflation hφ hS, ?_⟩
  intro B' E' G' W' _ _ _ _ _ _ f p' hp' ρ' φ' hφ' fLift hfLift σ hσ τ hτ hτs
  have hS' := CoveringCocycle.coboundarySequence_shortExact (L.pullback f) p' hp'
  exact ⟨CoveringCocycle.inflation hφ' hS', CoveringCocycle.inflation_injective hφ' hS',
    CoveringCocycle.sheafH1Comap_eq_zero_iff_mem_range_inflation hφ' hS',
    CoveringCocycle.inflation_naturality L p hp ρ φ hφ hS f p' hp' ρ' φ' hφ' hS' fLift hfLift σ
      hσ τ hτ hτs⟩

end HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayInflation
