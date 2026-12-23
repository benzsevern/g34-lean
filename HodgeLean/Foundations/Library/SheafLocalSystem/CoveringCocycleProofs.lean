module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleNaturality
public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleDescent

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleProofs

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

theorem coboundarySequence_exact_aux {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).Exact :=
  coboundarySequence_exact_of_covering L p hp

theorem coboundaryHom_epi_aux {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    Epi (coboundaryHom L p hp) :=
  coboundaryHom_epi_of_covering L p hp

theorem inflation_naturality_aux {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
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
  inflation_naturality_of_lift L p hp ρ φ hφ hS f p' hp' ρ' φ' hφ' hS' fLift hfLift σ hσ τ hτ hτs z

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleProofs
