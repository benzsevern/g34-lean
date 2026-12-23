module

public import HodgeLean.Foundations.Library.BaseChange.CohomologyComparison
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Actual initial and positive cone lifts give bijectivity of every
positive cohomology comparison, including the initial boundary case.
Source: Hartshorne, Algebraic Geometry, III.12.1, comparison cone argument. -/
theorem cohomologyComparison_bijective_from_cone_lifts
    {R : Type u} [CommRing R]
    (C P : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (e : ∀ i, P i →ₗ[R] P (i + 1))
    (v : ∀ i, P i →ₗ[R] C i)
    (hv : ∀ i, (δ i).comp (v i) = (v (i + 1)).comp (e i))
    (hinit : ∀ (u : C 0) (p : P 1), δ 0 u = v 1 p → e 1 p = 0 →
      ∃! x : P 0, v 0 x = u ∧ e 0 x = p)
    (hlift : ∀ (q : ℕ) (u : C (q + 1)) (p : P (q + 2)),
      δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
      ∃ (x : P (q + 1)) (t : C q),
        u = v (q + 1) x + δ q t ∧ p = e (q + 1) x) :
    ∀ q, Function.Bijective
      (cohomologyComparison (e q) (e (q + 1)) (δ q) (δ (q + 1))
        (v q) (v (q + 1)) (v (q + 2)) (hv q) (hv (q + 1)))
 := by
  intro q
  apply cohomologyComparison_bijective_of_lifts
  · intro u
    obtain ⟨x, t, hu, hx⟩ := hlift q u.val 0 (by
      rw [map_zero]; exact u.property) (map_zero _)
    exact ⟨⟨x, hx.symm⟩, t, hu⟩
  · intro t p ht
    cases q with
    | zero =>
      obtain ⟨x, hx, _⟩ := hinit t p.val ht p.property
      exact ⟨x, hx.2⟩
    | succ q =>
      obtain ⟨x, _, _, hp⟩ := hlift q t p.val ht p.property
      exact ⟨x, hp.symm⟩

#print axioms cohomologyComparison_bijective_from_cone_lifts
end HodgeLean.Foundations.Library.BaseChange
