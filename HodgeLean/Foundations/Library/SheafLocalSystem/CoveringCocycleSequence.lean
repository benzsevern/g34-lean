module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleProofs

@[expose] public section

/-!
# The cocycle sequence of a quotient covering (open pieces of the inflation map of unit C9)

For a quotient covering `p : E → B` by `G` and a rational local system `L` on `B`, the sequence
`0 → L → p_*(p^*L) → Z → 0` (`Z` the cocycle sheaf, the last map the coboundary
`t ↦ (k ↦ k · t - t)`) is short exact, and the inflation map it defines
(`CoveringCocycle.inflation`) is natural in morphisms of quotient coverings. Consumer: the body
of `CartanLerayInflation.quotientCovering_sheafH1_inflation_aux`, assembled from these
statements and `CoveringCocycle.inflation_injective`,
`CoveringCocycle.sheafH1Comap_eq_zero_iff_mem_range_inflation`.

* `coboundarySequence_exact`: exactness at `p_*(p^*L)`: a section of `p^*L` over `p⁻¹ U`
  fixed by the deck group is the pullback of a flat section of `L` over `U` (descent along the
  sheets of an evenly covered neighbourhood).
* `coboundaryHom_epi`: the coboundary map is an epimorphism of sheaves: over a neighbourhood
  `V` with `p⁻¹ V = ⊔_g g · V₀`, sections over `p⁻¹ V` form a coinduced module and every cocycle
  is a coboundary (Shapiro's lemma).
* `coboundarySequence_shortExact`: short exactness, from the two and
  `ExtOneComap.toAbSheafComapHom_mono`.
* `inflation_naturality`: naturality of the inflation map.

Implication from these statements to the inflation statement, not claimed here: it is the body
of `quotientCovering_sheafH1_inflation_aux`.
General topology, sheaf cohomology and group cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

open HodgeLean.Foundations.Program

/-- **Exactness of the cocycle sequence at `p_*(p^*L)`.** For a quotient covering `p : E → B` by `G`
and a rational local system `L` on `B`, a section of `p^*L` over `p⁻¹ U` killed by every `k · t - t`
is the pullback of a flat section of `L` over `U`. Consumer: `coboundarySequence_shortExact`.
Source: Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957),
§5.1–5.2 (the sheaf `p_*(p^*F)` of a Galois covering and its invariants `F`; citation not checked
against the text); Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.40 (covering space actions;
citation not checked against the text). -/
theorem coboundarySequence_exact {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).Exact :=
  CoveringCocycleProofs.coboundarySequence_exact_aux L p hp

example {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).Exact :=
  coboundarySequence_exact L p hp

/-- **The coboundary map of a quotient covering is an epimorphism of sheaves.** Every cocycle of
`Gᵐᵒᵖ` in sections of `p^*L` over `p⁻¹ U` is, near each point of `U`, a coboundary. Consumer:
`coboundarySequence_shortExact`. Source: Brown, *Cohomology of Groups*, GTM 87 (1982), §III.5, Prop.
5.2 and §III.6, Prop. 6.2 (Shapiro's lemma; `H¹` of a coinduced module vanishes; citation not
checked against the text); Grothendieck, Tôhoku Math. J. 9 (1957), §5.2 (citation not checked
against the text). -/
theorem coboundaryHom_epi {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    Epi (coboundaryHom L p hp) :=
  CoveringCocycleProofs.coboundaryHom_epi_aux L p hp

example {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    Epi (coboundaryHom L p hp) :=
  coboundaryHom_epi L p hp

/-- **The cocycle sequence of a quotient covering is short exact.**
Source: `coboundarySequence_exact`, `coboundaryHom_epi`, `ExtOneComap.toAbSheafComapHom_mono`;
Mathlib `IsQuotientMap.surjective`. -/
theorem coboundarySequence_shortExact {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact :=
  have := ExtOneComap.toAbSheafComapHom_mono L p hp.toIsQuotientMap.surjective
  have := coboundaryHom_epi L p hp
  { exact := coboundarySequence_exact L p hp }

/-- **Naturality of the inflation map.** For a morphism of quotient coverings (a map `f : B' → B`, a
lift `fLift : E' → E` equivariant along `σ : G' →* G`) and a coefficient map `τ` that is pullback of
sections along `fLift`, the inflation maps satisfy
`inflation' ∘ groupCohomology.map σᵒᵖ τ = sheafH1Comap f ∘ inflation`. Consumer: the body of
`CartanLerayInflation.quotientCovering_sheafH1_inflation_aux`. Source: Grothendieck, *Sur quelques
points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2, Thm. 5.2.1 (functoriality of the
spectral sequence of a Galois covering; citation not checked against the text); Mathlib
`CategoryTheory.Sheaf.H.δ_naturality`. -/
theorem inflation_naturality {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact)
    {B' E' G' W' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [Group G']
    [MulAction G' E'] [AddCommGroup W'] [Module ℚ W'] (f : C(B', B)) (p' : C(E', B'))
    (hp' : IsQuotientCoveringMap p' G') (ρ' : Representation ℚ G'ᵐᵒᵖ W')
    (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W')
    (hφ' : (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ')
    (hS' : (ShortComplex.mk ((L.pullback f).toAbSheafComapHom p')
      (coboundaryHom (L.pullback f) p' hp') (comap_coboundaryHom (L.pullback f) p' hp')).ShortExact)
    (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : G' →* G)
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y)
    (τ : W →ₗ[ℚ] W') (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ)
    (hτs : L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ)
    (z : groupCohomology.H1 (Rep.of ρ)) :
    inflation hφ' hS' ((groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom z) =
      L.sheafH1Comap f (inflation hφ hS z) :=
  CoveringCocycleProofs.inflation_naturality_aux L p hp ρ φ hφ hS f p' hp' ρ' φ' hφ' hS' fLift
    hfLift σ hσ τ hτ hτs z

example {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    inflation hφ (coboundarySequence_shortExact L p hp) 0 = 0 :=
  map_zero _

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle
