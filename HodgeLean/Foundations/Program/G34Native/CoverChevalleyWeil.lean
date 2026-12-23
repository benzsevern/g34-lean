module

public import HodgeLean.Foundations.Program.G34Native.FiniteCoverChevalleyWeil

@[expose] public section

/-! # Finite Chevalley–Weil formulas for the retained cover record -/
set_option maxHeartbeats 400000
noncomputable section
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
variable {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r)

/-- The retained nontrivial local generators and the absence of other ramification identify
the actual branch set with the retained ordered branch values.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8; the Galois ramification index formula. -/
theorem GaloisCurveCover.branchSet_eq : b4_branchSet ℂ ℂ D.map = Set.range D.branch := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hn
    have hs := D.unramified_elsewhere x hn
    have he := b4cov_ramIndex_galois (by simp) (by simp) D.holomorphic_action D.map
      D.holomorphic_map D.galois x
    rw [hs] at he
    norm_num at he
    change 2 ≤ b4_ramIndex ℂ ℂ D.map x at hx
    omega
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx, hr⟩ := D.rotation i
    refine ⟨x, ?_, hx⟩
    change 2 ≤ b4_ramIndex ℂ ℂ D.map x
    rw [b4cov_ramIndex_galois (by simp) (by simp) D.holomorphic_action D.map
      D.holomorphic_map D.galois x, ← hr.2.1]
    have hp := orderOf_pos (D.root i)
    have hn : orderOf (D.root i) ≠ 1 := fun h ↦ D.root_nontrivial i (orderOf_eq_one_iff.mp h)
    omega

/-- The topological multiplicity formula uses the actual retained rotation generators.
Source: Chevalley–Weil, Abh. Math. Sem. Hamburg 10 (1934);
Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10. -/
theorem GaloisCurveCover.top_multiplicity {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : ∃ g v, ρ g v ≠ v) :
    (Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) : ℝ) =
      (∑ i, (Module.finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) : ℝ)) -
        2 * Module.finrank ℂ V :=
  galoisCW_finite_topCW D.C D.holomorphic_action D.map D.holomorphic_map
    D.surjective D.galois D.branch D.branch_injective D.root (D.branchSet_eq) D.rotation ρ hρ

/-- The holomorphic multiplicity formula uses those same positive rotation generators.
Source: Chevalley–Weil, Abh. Math. Sem. Hamburg 10 (1934);
Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10. -/
theorem GaloisCurveCover.holo_multiplicity {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : ∃ g v, ρ g v ≠ v) :
    (Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_formAct ℂ (C := D.C) g)
      (b3_HolForm ℂ D.C)) : ℝ) = ∑ i, b4_age (ρ (D.root i)) - Module.finrank ℂ V :=
  galoisCW_finite_holoCW D.C D.holomorphic_action D.map D.holomorphic_map
    D.surjective D.galois D.branch D.branch_injective D.root (D.branchSet_eq) D.rotation ρ hρ

#print axioms GaloisCurveCover.branchSet_eq
#print axioms GaloisCurveCover.top_multiplicity
#print axioms GaloisCurveCover.holo_multiplicity
end HodgeLean.Foundations.Program.G34Native
