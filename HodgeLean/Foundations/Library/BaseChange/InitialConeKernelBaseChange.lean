module

public import HodgeLean.Foundations.Library.BaseChange.ExactTailKernelBaseChange
public import HodgeLean.Foundations.Library.BaseChange.FlatComparisonCone

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The canonical kernel comparison for the initial differential of the
bounded flat comparison cone is bijective over every coefficient algebra.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal comparison. -/
theorem initial_cone_kernel_baseChange_bijective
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
    let b := ((δ 0).coprod (-v 1)).prod
      (-(e 1).comp (LinearMap.snd R (C 0) (P 1)))
    Function.Bijective (TwoChartCech.kerBaseChangeHom b A) := by
  let D : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (C i × P (i + 1))
  let d : ∀ i, D i →ₗ[R] D (i + 1) := fun i =>
    (((δ i).comp (LinearMap.fst R _ _)) -
      ((v (i + 1)).comp (LinearMap.snd R _ _))).prod
      (-(e (i + 1)).comp (LinearMap.snd R _ _))
  have hflat (i : ℕ) : Module.Flat R (D i) := by
    letI := hcflat i
    letI := hpflat (i + 1)
    exact flat_prod
  have hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (D i) := by
    obtain ⟨N, hN⟩ := hcbd
    obtain ⟨M, hM⟩ := hpbd
    refine ⟨max N M, fun i hi => ?_⟩
    letI := hN i (by omega)
    letI := hM (i + 1) (by omega)
    exact inferInstanceAs (Subsingleton (C i × P (i + 1)))
  have h := exact_tail_kernel_baseChange_bijective (A := A) D d hflat hbd
    (comparison_cone_exact C P δ e v hδ he hv hlift) 0
  have hd : d 0 = ((δ 0).coprod (-v 1)).prod
      (-(e 1).comp (LinearMap.snd R (C 0) (P 1))) := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact sub_eq_add_neg _ _
    · rfl
  rw [hd] at h
  exact h

#print axioms initial_cone_kernel_baseChange_bijective
end HodgeLean.Foundations.Library.BaseChange
