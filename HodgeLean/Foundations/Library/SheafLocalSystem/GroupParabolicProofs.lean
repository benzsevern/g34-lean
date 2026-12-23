module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupParabolicDefs

@[expose] public section

/-!
# Algebraic core of DW1 Lemma 1.2: proofs (unit C10)

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473, read through DW1 §1.3, Lemma 1.2; §6, l.400 (parabolic
cocycles of a tuple along standard loops).

Body of `groupCohomology_map_H1π_eq_zero_iff_mem_range` (filled). Module family with no proof in its closure
(`GroupParabolic{Defs,Proofs,,Checks}`): group cohomology only, no sheaf input, so the finished statements and their
checks do not depend on the proof of units C9/C10.
-/

noncomputable section

open groupCohomology

namespace HodgeLean.Foundations.Library.SheafLocalSystem.GroupParabolicProofs

universe u

/-- A 1-cocycle that vanishes at `g` vanishes at every integer power of `g`.
Source: Mathlib `groupCohomology.mem_cocycles₁_iff`, `groupCohomology.cocycles₁_map_inv`. -/
theorem cocycle_zpow_eq_zero_of_eq_zero {k G : Type u} [CommRing k] [Group G] {A : Rep k G}
    (y : cocycles₁ A) {g : G} (hg : y g = 0) (n : ℤ) : y (g ^ n) = 0 := by
  have hinv : y g⁻¹ = 0 := by
    have h := cocycles₁_map_inv y g
    rw [hg, neg_zero] at h
    have h' := congrArg (A.ρ g⁻¹) h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at h'
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, (mem_cocycles₁_iff (⇑y)).1 y.2, hg, map_zero, zero_add, ih]
  | pred n ih =>
    rw [zpow_sub_one, (mem_cocycles₁_iff (⇑y)).1 y.2, hinv, map_zero, zero_add, ih]

/-- Body of `groupCohomology_map_H1π_eq_zero_iff_mem_range`. -/
theorem groupCohomology_map_H1π_eq_zero_iff_mem_range_aux {k G H : Type u} [CommRing k] [Group G]
    [Group H] {A : Rep k G} {B : Rep k H} (φ : H →* G) (ψ : Rep.res φ A ⟶ B)
    (hψ : Function.Bijective ψ.hom) (t : H) (ht : ∀ h : H, h ∈ Subgroup.zpowers t)
    (x : cocycles₁ A) :
    (groupCohomology.map φ ψ 1).hom ((H1π A).hom x) = 0 ↔
      x (φ t) ∈ LinearMap.range (A.ρ (φ t) - 1) := by
  have hmap : (groupCohomology.map φ ψ 1).hom ((H1π A).hom x) =
      (H1π B).hom ((mapCocycles₁ φ ψ).hom x) := by
    have h := congrArg (fun m ↦ m.hom x) (H1π_comp_map (f := φ) (φ := ψ))
    exact h
  rw [hmap]
  refine (H1π_eq_zero_iff _).trans ?_
  have hcoe : (⇑((mapCocycles₁ φ ψ).hom x) : H → B) = fun h ↦ ψ.hom (x (φ h)) := rfl
  rw [hcoe]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := hψ.2 w
    have h1 := congrFun hw t
    rw [d₀₁_hom_apply] at h1
    refine ⟨v, hψ.1 ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← h1, ← Rep.hom_comm_apply ψ t v]
    rfl
  · rintro ⟨v, hv⟩
    let c : cocycles₁ A := ⟨(d₀₁ A).hom v, d₀₁_apply_mem_cocycles₁ v⟩
    have hc : ∀ g, c g = A.ρ g v - v := fun g ↦ rfl
    have hyt : (x - c) (φ t) = 0 := by
      rw [cocycles₁.coe_sub, Pi.sub_apply, hc, ← hv, LinearMap.sub_apply, Module.End.one_apply,
        sub_self]
    refine ⟨ψ.hom v, funext fun h ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (ht h)
    have hy := cocycle_zpow_eq_zero_of_eq_zero (x - c) hyt n
    rw [cocycles₁.coe_sub, Pi.sub_apply, hc, sub_eq_zero, ← map_zpow φ t n] at hy
    rw [d₀₁_hom_apply, hy, map_sub, ← Rep.hom_comm_apply ψ (t ^ n) v]
    rfl


end HodgeLean.Foundations.Library.SheafLocalSystem.GroupParabolicProofs
