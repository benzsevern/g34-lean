module

public import HodgeLean.Foundations.Library.BaseChange.FiniteConeLift
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- A bounded complex with finite positive cohomology has a finite free
comparison in positive degrees, with explicit lifts of all cone cycles.
Degree zero is deliberately zero, before the projective initial-term construction.
Source: Hartshorne, Algebraic Geometry, III.12.1, descending finite approximation. -/
theorem descending_finite_free_comparison
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (N : ℕ) (C : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (hbound : ∀ i, N ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (δ (i + 1)) ⧸
        (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype)) :
    ∃ (n : ℕ → ℕ)
      (e : ∀ i, (Fin (n i) → R) →ₗ[R] (Fin (n (i + 1)) → R))
      (v : ∀ i, (Fin (n i) → R) →ₗ[R] C i),
      (∀ i, (e (i + 1)).comp (e i) = 0) ∧
      (∀ i, (δ i).comp (v i) = (v (i + 1)).comp (e i)) ∧
      n 0 = 0 ∧ (∀ i, N + 1 ≤ i → n i = 0) ∧
      ∀ (q : ℕ) (u : C (q + 1)) (p : Fin (n (q + 2)) → R),
        δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
        ∃ (x : Fin (n (q + 1)) → R) (t : C q),
          u = v (q + 1) x + δ q t ∧ p = e (q + 1) x := by
  induction N generalizing C with
  | zero =>
    let n : ℕ → ℕ := fun _ => 0
    refine ⟨n, fun _ => 0, fun _ => 0, ?_, ?_, rfl, ?_, ?_⟩
    · intro i; exact LinearMap.zero_comp _
    · intro i; simp only [LinearMap.comp_zero, LinearMap.zero_comp]
    · intro i _; rfl
    · intro q u p _ _
      letI := hbound (q + 1) (Nat.zero_le _)
      refine ⟨0, 0, ?_, ?_⟩
      · simp only [LinearMap.zero_apply, map_zero, add_zero]
        exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
  | succ N ih =>
    let C' : ℕ → ModuleCat.{u} R := fun i => C (i + 1)
    let δ' : ∀ i, C' i →ₗ[R] C' (i + 1) := fun i => δ (i + 1)
    obtain ⟨n', e', v', he', hv', hn0', hnb', hlifts'⟩ := ih C' δ'
      (fun i => hδ (i + 1)) (fun i hi => hbound (i + 1) (by omega))
      (fun i => hfin (i + 1))
    letI := hfin 0
    obtain ⟨n₁, l, d, hld, hdd, hlift⟩ := finite_cone_free_lift
      (δ 0) (δ 1) (v' 1) (e' 1) (hδ 0)
    let n : ℕ → ℕ | 0 => 0 | 1 => n₁ | i + 2 => n' (i + 1)
    let e : ∀ i, (Fin (n i) → R) →ₗ[R] (Fin (n (i + 1)) → R)
      | 0 => 0 | 1 => d | i + 2 => e' (i + 1)
    let v : ∀ i, (Fin (n i) → R) →ₗ[R] C i
      | 0 => 0 | 1 => l | i + 2 => v' (i + 1)
    refine ⟨n, e, v, ?_, ?_, rfl, ?_, ?_⟩
    · intro i
      match i with
      | 0 => exact LinearMap.comp_zero _
      | 1 => exact hdd
      | i + 2 => exact he' (i + 1)
    · intro i
      match i with
      | 0 => simp only [e, v, LinearMap.comp_zero]
      | 1 => exact hld
      | i + 2 => exact hv' (i + 1)
    · intro i hi
      match i with
      | 0 => omega
      | 1 => omega
      | i + 2 => exact hnb' (i + 1) (by omega)
    · intro q
      match q with
      | 0 => exact hlift
      | q + 1 => exact hlifts' q

#print axioms descending_finite_free_comparison
end HodgeLean.Foundations.Library.BaseChange
