module

public import HodgeLean.Foundations.RepFoundationsPairing

@[expose] public section

/-! # Occurrence of both partners under an invariant perfect pairing -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An invariant perfect pairing forces every occurring simple constituent's conjugate
partner to occur in the same ambient representation.
Source: Serre, Linear Representations of Finite Groups, §§2.3, 2.6;
`rfd_exists_mult_pair` and `rfd_finrank_invPairs_conj`. -/
theorem conjugateOccurrence_positive
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (σ σbar : FDRep ℂ G) (hσ : Simple σ)
    (hchar : ∀ g, σbar.character g = star (σ.character g))
    (hpos : 0 < Module.finrank ℂ (rfd_mult σ ρ)) :
    0 < Module.finrank ℂ (rfd_mult σbar ρ) := by
  obtain ⟨φ, hφ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨β, hβ, x₀, y₀, h₀, _⟩ :=
    rfd_exists_spanning σ σbar (rfd_finrank_invPairs_conj σ σbar hσ hchar)
  have hβ0 : β ≠ 0 := by
    intro hz
    exact h₀ (by rw [hz]; rfl)
  obtain ⟨ψ, x, y, hxy⟩ := rfd_exists_mult_pair ρ ω hω hωG σ σbar hσ β hβ hβ0 φ hφ
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨ψ, ?_⟩
  intro hz
  apply hxy
  rw [hz]
  change ω (φ.val x) ((0 : σbar →ₗ[ℂ] V) y) = 0
  rw [LinearMap.zero_apply, map_zero]

/-- Positivity of the occurrence rank is independent of the choice of conjugate partner.
Source: Serre, §§2.3, 2.6, duality for a representation with an invariant perfect pairing. -/
theorem conjugateOccurrence_positive_iff
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (σ σbar : FDRep ℂ G) (hσ : Simple σ)
    (hchar : ∀ g, σbar.character g = star (σ.character g)) :
    0 < Module.finrank ℂ (rfd_mult σ ρ) ↔
      0 < Module.finrank ℂ (rfd_mult σbar ρ) := by
  constructor
  · exact conjugateOccurrence_positive ρ ω hω hωG σ σbar hσ hchar
  · exact conjugateOccurrence_positive ρ ω hω hωG σbar σ
      (rfd_simple_conj σ σbar hσ hchar) (fun g => by rw [hchar, star_star])

#print axioms conjugateOccurrence_positive
#print axioms conjugateOccurrence_positive_iff
end HodgeLean.Foundations
