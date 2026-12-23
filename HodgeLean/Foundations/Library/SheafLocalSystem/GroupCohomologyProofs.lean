module

public import HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected
public import HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup
public import HodgeLean.Foundations.Library.SheafLocalSystem.CartanLeray

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

theorem sheafH1_localSystem_equiv_groupCohomology_aux (L : d1_LocalSystem B)
    [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [ContractibleSpace E] (p : E → B) (hp : IsCoveringMap p)
    (x₀ : B) {ι : Type} (B' : ι → Type) [∀ i, TopologicalSpace (B' i)]
    [∀ i, PathConnectedSpace (B' i)] [∀ i, LocallyPathConnectedSpace (B' i)]
    (E' : ι → Type) [∀ i, TopologicalSpace (E' i)] [∀ i, ContractibleSpace (E' i)]
    (p' : ∀ i, E' i → B' i) (hp' : ∀ i, IsCoveringMap (p' i))
    (f : ∀ i, C(B' i, B)) (x' : ∀ i, B' i) (γ : ∀ i, Path x₀ (f i (x' i))) :
    ∃ (e : Sheaf.H.{0} L.toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of (L.monodromy x₀)))
      (e' : ∀ i, Sheaf.H.{0} (L.pullback (f i)).toAbSheaf 1 ≃+
        groupCohomology.H1 (Rep.of ((L.pullback (f i)).monodromy (x' i)))),
      ∀ i c, e' i (L.sheafH1Comap (f i) c) = L.monodromyH1Comap (f i) (x' i) (γ i) (e c) := by
  have : LocallyPathConnectedSpace E :=
    HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected.locallyPathConnectedSpace_of_isLocalHomeomorph
      hp.isLocalHomeomorph
  have hE' : ∀ i, LocallyPathConnectedSpace (E' i) := fun i ↦
    HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected.locallyPathConnectedSpace_of_isLocalHomeomorph
      (hp' i).isLocalHomeomorph
  have hq := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.isQuotientCoveringMap_deck hp
  obtain ⟨e₀, he₀⟩ := hq.surjective x₀
  obtain ⟨φ, hφf, hφ, hbij⟩ := L.flatSections_eval_deckSectionCoefficient hp ⟨e₀, he₀⟩
  obtain ⟨e₁, hnat⟩ := L.sheafH1_equiv_H1_of_quotientCovering ⟨p, hp.continuous⟩ hq
    (HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected.subsingleton_sheafH_pullback_of_covering
      L hp 1 one_pos) (L.deckFiberMonodromy hp ⟨e₀, he₀⟩) φ hφ
  have key : ∀ i, ∃ e'' : Sheaf.H.{0} (L.pullback (f i)).toAbSheaf 1 ≃+
      groupCohomology.H1 (Rep.of ((L.pullback (f i)).monodromy (x' i))),
      ∀ c, e'' (L.sheafH1Comap (f i) c) =
        L.monodromyH1Comap (f i) (x' i) (γ i) (L.deckH1ToMonodromyH1 hp ⟨e₀, he₀⟩ (e₁ c)) := by
    intro i
    have := hE' i
    have hq' :=
      HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.isQuotientCoveringMap_deck (hp' i)
    obtain ⟨e₀', he₀'⟩ := hq'.surjective (x' i)
    obtain ⟨φ', hφf', hφ', hbij'⟩ :=
      (L.pullback (f i)).flatSections_eval_deckSectionCoefficient (hp' i) ⟨e₀', he₀'⟩
    obtain ⟨fLift, hfLift, σ, hτ, hσ, hpc, hsq⟩ := L.deckH1_naturality_of_lift hp ⟨e₀, he₀⟩ (hp' i)
      (f i) ⟨e₀', he₀'⟩ (γ i) φ hφf φ' hφf'
    obtain ⟨e'', he''⟩ := hnat (f i) ⟨p' i, (hp' i).continuous⟩ hq'
      (HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected.subsingleton_sheafH_pullback_of_covering
        (L.pullback (f i)) (hp' i) 1 one_pos) _ φ' hφ' fLift hfLift σ hσ _ hτ hpc
    refine ⟨e''.trans (AddEquiv.ofBijective _ hbij'), fun c ↦ ?_⟩
    change (L.pullback (f i)).deckH1ToMonodromyH1 (hp' i) ⟨e₀', he₀'⟩
      (e'' (L.sheafH1Comap (f i) c)) = _
    rw [he'' c]
    exact hsq (e₁ c)
  choose e' he' using key
  exact ⟨e₁.trans (AddEquiv.ofBijective _ hbij), e', he'⟩

end d1_LocalSystem

end HodgeLean.Foundations.Program
