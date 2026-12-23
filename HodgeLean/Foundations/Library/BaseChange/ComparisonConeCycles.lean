module

public import HodgeLean.Foundations.Library.BaseChange.DescendingFiniteComparison
public import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCycles

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Explicit cone-cycle lifts imply exactness of the literal comparison cone.
Source: Hartshorne, Algebraic Geometry, III.12.1, comparison cone. -/
theorem comparison_cone_exact
    {R : Type u} [CommRing R]
    (C P : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (e : ∀ i, P i →ₗ[R] P (i + 1))
    (v : ∀ i, P i →ₗ[R] C i)
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hv : ∀ i, (δ i).comp (v i) = (v (i + 1)).comp (e i))
    (hlift : ∀ (q : ℕ) (u : C (q + 1)) (p : P (q + 2)),
      δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
      ∃ (x : P (q + 1)) (t : C q),
        u = v (q + 1) x + δ q t ∧ p = e (q + 1) x) :
    let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
    let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
      (((δ i).comp (LinearMap.fst R _ _)) -
        ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
        (-(e (i + 1)).comp (LinearMap.snd R _ _))
    ∀ i, LinearMap.range (d i) = LinearMap.ker (d (i + 1)) := by
  dsimp only
  intro i
  apply le_antisymm
  · rintro _ ⟨⟨u, p⟩, rfl⟩
    change (δ (i + 1) (δ i u - v (i + 1) p) -
      v (i + 2) (-e (i + 1) p), -e (i + 2) (-e (i + 1) p)) = 0
    apply Prod.ext
    · change _ = 0
      rw [map_sub, map_neg, ← LinearMap.comp_apply, hδ i,
        LinearMap.zero_apply, zero_sub, ← LinearMap.comp_apply, hv (i + 1)]
      exact sub_self _
    · change -e (i + 2) (-e (i + 1) p) = 0
      rw [map_neg, ← LinearMap.comp_apply, he (i + 1), LinearMap.zero_apply, neg_zero, neg_zero]
  · intro z hz
    have h : δ (i + 1) z.1 - v (i + 2) z.2 = 0 ∧ -e (i + 2) z.2 = 0 :=
      ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
    obtain ⟨x, t, hu, hp⟩ := hlift i z.1 z.2 (sub_eq_zero.mp h.1)
      (neg_eq_zero.mp h.2)
    refine ⟨(t, -x), ?_⟩
    apply Prod.ext
    · change δ i t - v (i + 1) (-x) = z.1
      rw [map_neg, sub_neg_eq_add, hu]
      exact add_comm _ _
    · change -e (i + 1) (-x) = z.2
      rw [map_neg, neg_neg, hp]

#print axioms comparison_cone_exact
end HodgeLean.Foundations.Library.BaseChange
