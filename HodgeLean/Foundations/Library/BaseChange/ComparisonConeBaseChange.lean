module

public import HodgeLean.Foundations.Library.BaseChange.FlatComparisonCone
public import HodgeLean.Foundations.Library.BaseChange.FlatCyclesBaseChange

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The actual bounded flat comparison cone stays exact after arbitrary scalar extension.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal comparison. -/
theorem comparison_cone_baseChange_exact
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (C P : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (e : ∀ i, P i →ₗ[R] P (i + 1))
    (v : ∀ i, P i →ₗ[R] C i)
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hv : ∀ i, (δ i).comp (v i) = (v (i + 1)).comp (e i))
    (hcflat : ∀ i, Module.Flat R (C i))
    (hpflat : ∀ i, Module.Flat R (P i))
    (hcbd : ∃ N, ∀ i, N ≤ i → Subsingleton (C i))
    (hpbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hlift : ∀ (q : ℕ) (u : C (q + 1)) (p : P (q + 2)),
      δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
      ∃ (x : P (q + 1)) (t : C q),
        u = v (q + 1) x + δ q t ∧ p = e (q + 1) x) :
    let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
    let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
      (((δ i).comp (LinearMap.fst R _ _)) -
        ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
        (-(e (i + 1)).comp (LinearMap.snd R _ _))
    ∀ i, LinearMap.range ((d i).baseChange A) =
      LinearMap.ker ((d (i + 1)).baseChange A) := by
  let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
  let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
    (((δ i).comp (LinearMap.fst R _ _)) -
      ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
      (-(e (i + 1)).comp (LinearMap.snd R _ _))
  change ∀ i, LinearMap.range ((d i).baseChange A) =
    LinearMap.ker ((d (i + 1)).baseChange A)
  exact baseChange_exact_of_flat_cycles D d
    (comparison_cone_exact C P δ e v hδ he hv hlift)
    (comparison_cone_cycles_flat C P δ e v hδ he hv hcflat hpflat hcbd hpbd hlift)

#print axioms comparison_cone_baseChange_exact
end HodgeLean.Foundations.Library.BaseChange
