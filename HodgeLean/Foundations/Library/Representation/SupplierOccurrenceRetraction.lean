module

public import HodgeLean.Foundations.Program.HurwitzPrymCovIsotypic

@[expose] public section

/-! # Equivariant retractions for actual occurrence maps -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.Program.G34Native

/-- An injective occurrence map splits equivariantly by the existing averaged projection.
The resulting retraction uses the original inclusion, not a replacement isomorphic summand.
Source: Serre, Linear Representations of Finite Groups, §1.5, Maschke's theorem;
`b4cov_exists_equivariantProj`. -/
theorem supplierOccurrence_retraction {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ p : Representation.IntertwiningMap σ ρ,
      p.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id := by
  have hR : ∀ g, LinearMap.range f.toLinearMap ≤
      (LinearMap.range f.toLinearMap).comap (σ g) := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨ρ g v, LinearMap.congr_fun (f.isIntertwining' g) v⟩
  obtain ⟨P, hP, hPu, hPc⟩ := b4cov_exists_equivariantProj σ _ hR
  let e := LinearEquiv.ofInjective f.toLinearMap hf
  let l := e.symm.toLinearMap ∘ₗ P.codRestrict _ hP
  have he (w : W) : f (l w) = P w := congrArg Subtype.val (e.apply_symm_apply _)
  let p : Representation.IntertwiningMap σ ρ :=
    ⟨l, fun g => by
      apply LinearMap.ext
      intro w
      apply hf
      exact (he (σ g w)).trans ((hPc g w).trans
        ((congrArg (σ g) (he w).symm).trans (LinearMap.congr_fun (f.isIntertwining' g) (l w)).symm))⟩
  refine ⟨p, ?_⟩
  apply LinearMap.ext
  intro v
  apply hf
  exact (he (f v)).trans (hPu (f v) ⟨v, rfl⟩)

/-- Positive occurrence rank of an irreducible representation gives an injective occurrence
map into the specified ambient representation.
Source: Serre, Linear Representations of Finite Groups, §2.2, Schur's lemma. -/
theorem supplierOccurrence_inclusion {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible]
    (hpos : 0 < Module.finrank ℂ (Representation.IntertwiningMap ρ σ)) :
    ∃ f : Representation.IntertwiningMap ρ σ, Function.Injective f := by
  letI := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : Representation.IntertwiningMap ρ σ)
  exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

/-- An occurring irreducible has a splitting using the same inclusion and the same ambient
representation. Both maps can subsequently be restricted to every subgroup.
Source: Serre, §§1.5, 2.2, Maschke's theorem and Schur's lemma. -/
theorem supplierOccurrence_split {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible]
    (hpos : 0 < Module.finrank ℂ (Representation.IntertwiningMap ρ σ)) :
    ∃ (f : Representation.IntertwiningMap ρ σ) (p : Representation.IntertwiningMap σ ρ),
      p.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id := by
  obtain ⟨f, hf⟩ := supplierOccurrence_inclusion ρ σ hpos
  obtain ⟨p, hp⟩ := supplierOccurrence_retraction ρ σ f hf
  exact ⟨f, p, hp⟩

#print axioms supplierOccurrence_inclusion
#print axioms supplierOccurrence_split
#print axioms supplierOccurrence_retraction
end HodgeLean.Foundations.Program.G34Native
