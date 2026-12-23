module

public import HodgeLean.Foundations.Library.BaseChange.InitialConeKernelBaseChange
public import HodgeLean.Foundations.Library.BaseChange.TensorInitialLifts
public import HodgeLean.Foundations.Library.BaseChange.ConeCohomologyComparison
public import HodgeLean.Foundations.Library.BaseChange.KernelComparison

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The original bounded flat comparison induces bijections on degree-zero
kernels and all positive cohomology groups after arbitrary scalar extension.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal comparison. -/
theorem universal_cone_comparison_bijective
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
        u = v (q + 1) x + δ q t ∧ p = e (q + 1) x)
    (hinit : ∀ (u : C 0) (p : P 1), δ 0 u = v 1 p → e 1 p = 0 →
      ∃! x : P 0, v 0 x = u ∧ e 0 x = p) :
    let hA : ∀ i, ((δ i).baseChange A).comp ((v i).baseChange A) =
        ((v (i + 1)).baseChange A).comp ((e i).baseChange A) := fun i => by
      rw [← LinearMap.baseChange_comp, hv i, LinearMap.baseChange_comp]
    Function.Bijective (TwoChartCech.kernelComparison
      ((e 0).baseChange A) ((δ 0).baseChange A)
      ((v 0).baseChange A) ((v 1).baseChange A) (hA 0)) ∧
    ∀ q, Function.Bijective
      (cohomologyComparison ((e q).baseChange A) ((e (q + 1)).baseChange A)
        ((δ q).baseChange A) ((δ (q + 1)).baseChange A)
        ((v q).baseChange A) ((v (q + 1)).baseChange A)
        ((v (q + 2)).baseChange A) (hA q) (hA (q + 1))) := by
  let hA : ∀ i, ((δ i).baseChange A).comp ((v i).baseChange A) =
      ((v (i + 1)).baseChange A).comp ((e i).baseChange A) := fun i => by
    rw [← LinearMap.baseChange_comp, hv i, LinearMap.baseChange_comp]
  have hi := tensor_initial_comparison_lifts (A := A) (e 0) (e 1) (δ 0)
    (v 0) (v 1) (he 0) (hv 0) hinit
    (initial_cone_kernel_baseChange_bijective C P δ e v hδ he hv
      hcflat hpflat hcbd hpbd hlift)
  constructor
  · constructor
    · intro x y hxy
      have h : (v 0).baseChange A x.val = (v 0).baseChange A y.val :=
        congrArg Subtype.val hxy
      have h₀ := hi ((v 0).baseChange A y.val) 0 (by
        have hcomm := LinearMap.congr_fun (hA 0) y.val
        change (δ 0).baseChange A ((v 0).baseChange A y.val) = _ at hcomm
        rw [hcomm, LinearMap.comp_apply, show (e 0).baseChange A y.val = 0 from y.property, map_zero])
        (map_zero _)
      apply Subtype.ext
      exact h₀.unique ⟨h, x.property⟩ ⟨rfl, y.property⟩
    · intro u
      obtain ⟨x, hx, _⟩ := hi u.val 0 (by
        rw [map_zero]; exact u.property) (map_zero _)
      exact ⟨⟨x, hx.2⟩, Subtype.ext hx.1⟩
  · exact cohomologyComparison_bijective_from_cone_lifts
      (fun i => ModuleCat.of A (TensorProduct R A (C i)))
      (fun i => ModuleCat.of A (TensorProduct R A (P i)))
      (fun i => (δ i).baseChange A) (fun i => (e i).baseChange A)
      (fun i => (v i).baseChange A) hA hi
      (tensor_cone_cycle_lifts C P δ e v
        (comparison_cone_baseChange_exact C P δ e v hδ he hv
          hcflat hpflat hcbd hpbd hlift))

#print axioms universal_cone_comparison_bijective
end HodgeLean.Foundations.Library.BaseChange
