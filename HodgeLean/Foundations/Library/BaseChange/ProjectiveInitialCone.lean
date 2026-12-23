module

public import HodgeLean.Foundations.Library.BaseChange.FlatComparisonCone
public import HodgeLean.Foundations.Library.BaseChange.FiniteInitialCone

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The actual initial cone cycles form a finite projective replacement term.
Source: Hartshorne, Algebraic Geometry, III.12.1, initial-term construction. -/
theorem finite_projective_initial_comparison_cycles
    {R : Type u} [CommRing R] [IsNoetherianRing R]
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
    [Module.Finite R (LinearMap.ker (δ 0))]
    [Module.Finite R (P 1)]
    (hlift : ∀ (q : ℕ) (u : C (q + 1)) (p : P (q + 2)),
      δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
      ∃ (x : P (q + 1)) (t : C q),
        u = v (q + 1) x + δ q t ∧ p = e (q + 1) x) :
    let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
    let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
      (((δ i).comp (LinearMap.fst R _ _)) -
        ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
        (-(e (i + 1)).comp (LinearMap.snd R _ _))
    Module.Finite R (LinearMap.ker (d 0)) ∧
      Module.Projective R (LinearMap.ker (d 0)) := by
  let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
  let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
    (((δ i).comp (LinearMap.fst R _ _)) -
      ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
      (-(e (i + 1)).comp (LinearMap.snd R _ _))
  change Module.Finite R (LinearMap.ker (d 0)) ∧
    Module.Projective R (LinearMap.ker (d 0))
  have hk : LinearMap.ker (d 0) =
      LinearMap.ker ((δ 0).coprod (-v 1)) ⊓
        LinearMap.ker ((e 1).comp (LinearMap.snd R (C 0) (P 1))) := by
    ext z
    change (δ 0 z.1 - v 1 z.2, -e 1 z.2) = (0, 0) ↔
      (δ 0 z.1 + -(v 1 z.2) = 0 ∧ e 1 z.2 = 0)
    simp only [Prod.mk.injEq, neg_eq_zero, sub_eq_add_neg]
  have hf := finite_initial_cone_cycles (δ 0) (v 1) (e 1)
  letI : Module.Finite R (LinearMap.ker (d 0)) := hk.symm ▸ hf
  letI := comparison_cone_cycles_flat C P δ e v hδ he hv hcflat hpflat hcbd hpbd hlift 0
  letI : Module.FinitePresentation R (LinearMap.ker (d 0)) :=
    Module.finitePresentation_of_finite R _
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

#print axioms finite_projective_initial_comparison_cycles
end HodgeLean.Foundations.Library.BaseChange
