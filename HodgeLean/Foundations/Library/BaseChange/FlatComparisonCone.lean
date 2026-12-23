module

public import HodgeLean.Foundations.Library.BaseChange.ComparisonConeCycles
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Binary products preserve module flatness. -/
theorem flat_prod {R U V : Type u} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
    [Module.Flat R U] [Module.Flat R V] : Module.Flat R (U × V) := by
  let F : Bool → Type u | false => U | true => V
  letI : ∀ i, AddCommGroup (F i) | false => inferInstance | true => inferInstance
  letI : ∀ i, Module R (F i) | false => inferInstance | true => inferInstance
  letI : ∀ i, Module.Flat R (F i) | false => inferInstance | true => inferInstance
  letI : Module.Flat R (∀ i, F i) := Module.Flat.of_linearEquiv
    (DFinsupp.linearEquivFunOnFintype : (Π₀ i, F i) ≃ₗ[R] (∀ i, F i)).symm
  let e : (∀ i, F i) ≃ₗ[R] U × V :=
    { toFun := fun f => (f false, f true)
      invFun := fun p => fun | false => p.1 | true => p.2
      left_inv := by intro f; funext b; cases b <;> rfl
      right_inv := by intro p; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Module.Flat.of_linearEquiv e.symm

/-- A bounded flat comparison cone with explicit cycle lifts has flat cycles.
Source: Hartshorne, Algebraic Geometry, III.12.1, flat comparison cone. -/
theorem comparison_cone_cycles_flat
    {R : Type u} [CommRing R]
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
    ∀ i, Module.Flat R (LinearMap.ker (d i)) := by
  let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
  let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
    (((δ i).comp (LinearMap.fst R _ _)) -
      ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
      (-(e (i + 1)).comp (LinearMap.snd R _ _))
  change ∀ i, Module.Flat R (LinearMap.ker (d i))
  apply bounded_flat_exact_cycles_flat D d
  · intro i
    letI := hcflat i
    letI := hpflat (i + 1)
    exact flat_prod
  · obtain ⟨N, hN⟩ := hcbd
    obtain ⟨M, hM⟩ := hpbd
    refine ⟨max N M, fun i hi => ?_⟩
    letI := hN i (by omega)
    letI := hM (i + 1) (by omega)
    exact inferInstanceAs (Subsingleton (C i × P (i + 1)))
  · exact comparison_cone_exact C P δ e v hδ he hv hlift

#print axioms flat_prod
#print axioms comparison_cone_cycles_flat
end HodgeLean.Foundations.Library.BaseChange
