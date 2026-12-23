module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveInitialCone

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- A bounded flat complex with finite cohomology has a bounded finite
projective comparison, with explicit cone-cycle lifts and a unique initial lift.
Source: Hartshorne, Algebraic Geometry, III.12.1, finite projective replacement. -/
theorem bounded_finite_projective_comparison
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (hflat : ∀ i, Module.Flat R (C i))
    (hbound : ∃ N, ∀ i, N ≤ i → Subsingleton (C i))
    [Module.Finite R (LinearMap.ker (δ 0))]
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (δ (i + 1)) ⧸
        (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype)) :
    ∃ (P : ℕ → ModuleCat.{u} R)
      (e : ∀ i, P i →ₗ[R] P (i + 1)) (v : ∀ i, P i →ₗ[R] C i),
      (∀ i, (e (i + 1)).comp (e i) = 0) ∧
      (∀ i, (δ i).comp (v i) = (v (i + 1)).comp (e i)) ∧
      (∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i)) ∧
      (∃ N, ∀ i, N ≤ i → Subsingleton (P i)) ∧
      (∀ (q : ℕ) (u : C (q + 1)) (p : P (q + 2)),
        δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
        ∃ (x : P (q + 1)) (t : C q),
          u = v (q + 1) x + δ q t ∧ p = e (q + 1) x) ∧
      ∀ (u : C 0) (p : P 1), δ 0 u = v 1 p → e 1 p = 0 →
        ∃! x : P 0, v 0 x = u ∧ e 0 x = p := by
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨n, e', v', he', hv', _, hn, hlifts⟩ :=
    descending_finite_free_comparison N C δ hδ hN hfin
  let P' : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (Fin (n i) → R)
  have hPbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P' i) := by
    refine ⟨N + 1, fun i hi => ?_⟩
    change Subsingleton (Fin (n i) → R)
    rw [hn i hi]
    infer_instance
  let b : (C 0 × P' 1) →ₗ[R] (C 1 × P' 2) :=
    (((δ 0).comp (LinearMap.fst R _ _)) -
      ((v' 1).comp (LinearMap.snd R _ _))).prod
      (-(e' 1).comp (LinearMap.snd R _ _))
  let I := LinearMap.ker b
  have hi : Module.Finite R I ∧ Module.Projective R I :=
    finite_projective_initial_comparison_cycles C P' δ e' v' hδ he' hv'
      hflat (fun _ => Module.Flat.of_free) ⟨N, hN⟩ hPbd hlifts
  let P : ℕ → ModuleCat.{u} R
    | 0 => ModuleCat.of R I | i + 1 => P' (i + 1)
  let e : ∀ i, P i →ₗ[R] P (i + 1)
    | 0 => (LinearMap.snd R _ _).comp I.subtype
    | i + 1 => e' (i + 1)
  let v : ∀ i, P i →ₗ[R] C i
    | 0 => (LinearMap.fst R _ _).comp I.subtype
    | i + 1 => v' (i + 1)
  have hI (x : I) : δ 0 x.val.1 = v' 1 x.val.2 ∧ e' 1 x.val.2 = 0 := by
    have h := x.property
    change (δ 0 x.val.1 - v' 1 x.val.2, -e' 1 x.val.2) = (0, 0) at h
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst h), neg_eq_zero.mp (congrArg Prod.snd h)⟩
  refine ⟨P, e, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      exact (hI x).2
    | succ i => exact he' (i + 1)
  · intro i
    cases i with
    | zero =>
      apply LinearMap.ext
      intro x
      exact (hI x).1
    | succ i => exact hv' (i + 1)
  · intro i
    cases i with
    | zero => exact hi
    | succ i => exact ⟨inferInstance, Module.Projective.of_free⟩
  · refine ⟨N + 1, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      change Subsingleton (Fin (n (i + 1)) → R)
      rw [hn (i + 1) hi]
      infer_instance
  · exact hlifts
  · intro u p h hp
    have hz : (u, p) ∈ I := by
      change (δ 0 u - v' 1 p, -e' 1 p) = (0, 0)
      exact Prod.ext (sub_eq_zero.mpr h) (by rw [hp, neg_zero])
    refine ⟨⟨(u, p), hz⟩, ⟨rfl, rfl⟩, ?_⟩
    intro x hx
    exact Subtype.ext (Prod.ext hx.1 hx.2)

#print axioms bounded_finite_projective_comparison
end HodgeLean.Foundations.Library.BaseChange
