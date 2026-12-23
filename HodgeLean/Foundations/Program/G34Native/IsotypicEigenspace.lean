module

public import HodgeLean.Foundations.Program.HurwitzPrym

@[expose] public section

/-! # Scalar group-ring actions and multiplicities in eigenspaces -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {G V M : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- Intertwiners carry a scalar group-ring action into the same scalar eigenspace.
Source: Serre, Linear Representations of Finite Groups, §§2.3, 6. -/
theorem homG_groupRing_scalar (ρ : Representation ℂ G V) (σ : Representation ℂ G M)
    (W : Submodule ℂ M) (a : G → ℂ) (c : ℂ)
    (hc : (∑ g, a g • ρ g) = c • LinearMap.id)
    (φ : b4_HomG ρ (fun g ↦ σ g) W) (v : V) :
    (∑ g, a g • σ g) (φ.val v) = c • φ.val v := by
  calc
    _ = φ.val ((∑ g, a g • ρ g) v) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, φ.property.2]
    _ = _ := by rw [hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- Filtering the target by the matching scalar eigenspace retains the full multiplicity.
Source: Serre, §§2.3, 6. -/
theorem homG_inf_matching_eigenspace (ρ : Representation ℂ G V)
    (σ : Representation ℂ G M) (W : Submodule ℂ M) (a : G → ℂ) (c : ℂ)
    (hc : (∑ g, a g • ρ g) = c • LinearMap.id) :
    b4_HomG ρ (fun g ↦ σ g) (W ⊓ Module.End.eigenspace (∑ g, a g • σ g) c) =
      b4_HomG ρ (fun g ↦ σ g) W := by
  apply le_antisymm
  · intro φ hφ
    exact ⟨fun v ↦ (hφ.1 v).1, hφ.2⟩
  · intro φ hφ
    refine ⟨fun v ↦ ⟨hφ.1 v, ?_⟩, hφ.2⟩
    exact Module.End.mem_eigenspace_iff.mpr (homG_groupRing_scalar ρ σ W a c hc ⟨φ, hφ⟩ v)

/-- Filtering by a different scalar eigenspace annihilates this constituent's multiplicity.
Source: Serre, §§2.3, 6. -/
theorem homG_inf_other_eigenspace (ρ : Representation ℂ G V)
    (σ : Representation ℂ G M) (W : Submodule ℂ M) (a : G → ℂ) (c d : ℂ)
    (hc : (∑ g, a g • ρ g) = c • LinearMap.id) (hcd : c ≠ d) :
    b4_HomG ρ (fun g ↦ σ g) (W ⊓ Module.End.eigenspace (∑ g, a g • σ g) d) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro φ hφ
  apply LinearMap.ext
  intro v
  have hW : φ ∈ b4_HomG ρ (fun g ↦ σ g) W := ⟨fun w ↦ (hφ.1 w).1, hφ.2⟩
  have hs := homG_groupRing_scalar ρ σ W a c hc ⟨φ, hW⟩ v
  have hd := Module.End.mem_eigenspace_iff.mp (hφ.1 v).2
  have hz : (c - d) • φ v = 0 := by rw [sub_smul, ← hs, hd, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hcd)

#print axioms homG_groupRing_scalar
#print axioms homG_inf_matching_eigenspace
#print axioms homG_inf_other_eigenspace
end HodgeLean.Foundations.Program.G34Native
