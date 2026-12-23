module

public import HodgeLean.Foundations.Program.HurwitzPrymRexCW
public import HodgeLean.Foundations.RepFoundationsCharacters

@[expose] public section

/-! # Characters and scalar separation for conjugate representations -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {G V W : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The conjugate representation has conjugate character, on the retained conjugate space.
Source: Serre, Linear Representations of Finite Groups, §§2.6, 6. -/
theorem conjugateRepresentation_trace (ρ : Representation ℂ G V) (g : G) :
    LinearMap.trace ℂ (HurwitzPrymRex_Bar V) (HurwitzPrymRex_barRep ρ g) =
      star (LinearMap.trace ℂ V (ρ g)) := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    HurwitzPrymRex_roots_bar]
  exact (map_multiset_sum (starRingEnd ℂ) _).symm

/-- Different scalar actions at one group element force every intertwiner to vanish.
Source: Serre, §§2.2, 2.6, central characters. -/
theorem intertwiner_zero_of_scalar (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) (z : G) (c d : ℂ) (hcd : c ≠ d)
    (hρ : ρ z = c • LinearMap.id) (hτ : τ z = d • LinearMap.id)
    (f : Representation.IntertwiningMap ρ τ) : f = 0 := by
  ext v
  have he := congrArg (fun L : V →ₗ[ℂ] W ↦ L v) (f.isIntertwining' z)
  simp only [LinearMap.comp_apply, hρ, hτ, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] at he
  have hz : (c - d) • f v = 0 := by rw [sub_smul, sub_eq_zero]; exact he
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hcd)

#print axioms conjugateRepresentation_trace
#print axioms intertwiner_zero_of_scalar
end HodgeLean.Foundations.Program.G34Native
