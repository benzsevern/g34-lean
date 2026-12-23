module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartPositive
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPositivePlanePeriod

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {n : ℕ} [NeZero n] (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i =
      Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)

include hr hnorm in
/-- A positive plane of half the ambient dimension in the negative eigenspace projects bijectively onto
the half-dimensional positive coordinates.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_negative_projection_bijective
    (F : Submodule ℂ (ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))))
    (hdim : Module.finrank ℂ F = n)
    (heig : F ≤ Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ)))
    (hpos : ∀ x ∈ F, x ≠ 0 →
      0 < (Complex.I * (weil_period_E d).baseChange ℂ x (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) x)).re) :
    Function.Bijective (fun x : F => fun i : Fin n =>
      (weil_chart_eigenBasis r hr).repr (x : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) (0, Sum.inl i)) := by
  let p : F →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i =>
    ((weil_chart_eigenBasis r hr).coord (0, Sum.inl i)).comp F.subtype
  have hinj : Function.Injective p := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hx0
    have hxne : (x : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) ≠ 0 := by
      intro h
      exact hx0 (Subtype.ext h)
    have hp := weil_chart_negative_positive d r hr hnorm x
      (Module.End.mem_eigenspace_iff.mp (heig x.property)) (hpos x x.property hxne)
    have hzero (i : Fin n) :
        (weil_chart_eigenBasis r hr).repr (x : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) (0, Sum.inl i) = 0 :=
      congrFun hx i
    simp only [hzero, Complex.normSq_zero, Finset.sum_const_zero] at hp
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)) hp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa using hdim)).mp hinj⟩

#print axioms weil_chart_negative_projection_bijective

open scoped Matrix ComplexOrder

include hr hnorm in
/-- A positive plane of half the ambient dimension in the negative eigenspace has the explicit negative
frame of a bounded matrix chart.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_negative_plane_graph
    (F : Submodule ℂ (ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))))
    (hdim : Module.finrank ℂ F = n)
    (heig : F ≤ Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ)))
    (hpos : ∀ x ∈ F, x ≠ 0 →
      0 < (Complex.I * (weil_period_E d).baseChange ℂ x (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) x)).re) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, (1 - Aᴴ * A).PosDef ∧
      F = Submodule.span ℂ (Set.range fun i : Fin n =>
        weil_period_eigen r (-1) (Sum.inl i) +
          ∑ j : Fin n, A j i • weil_period_eigen r (-1) (Sum.inr j)) := by
  classical
  let p : F →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i =>
    ((weil_chart_eigenBasis r hr).coord (0, Sum.inl i)).comp F.subtype
  let e : F ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective p
    (weil_chart_negative_projection_bijective d r hr hnorm F hdim heig hpos)
  let q : F →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i =>
    ((weil_chart_eigenBasis r hr).coord (0, Sum.inr i)).comp F.subtype
  let A := LinearMap.toMatrix' (q.comp e.symm.toLinearMap)
  have hupper (u : Fin n → ℂ) (i : Fin n) :
      (weil_chart_eigenBasis r hr).repr (e.symm u : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) (0, Sum.inl i) = u i :=
    congrFun (e.apply_symm_apply u) i
  have hlower (u : Fin n → ℂ) (i : Fin n) :
      (weil_chart_eigenBasis r hr).repr (e.symm u : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) (0, Sum.inr i) =
        (A *ᵥ u) i := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hrec (u : Fin n → ℂ) : (e.symm u : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) =
      (∑ i : Fin n, u i • weil_period_eigen r (-1) (Sum.inl i)) +
        ∑ i : Fin n, (A *ᵥ u) i • weil_period_eigen r (-1) (Sum.inr i) := by
    have h := weil_chart_eigen_reconstruction r hr 0 (e.symm u)
      (by simpa using Module.End.mem_eigenspace_iff.mp (heig (e.symm u).property))
    rw [Fintype.sum_sum_type] at h
    simpa only [weil_chart_eigenBasis_apply, hupper, hlower, ite_true] using h
  refine ⟨A, b60c_contraction_posDef A ?_, ?_⟩
  · intro u hu
    have hne : (e.symm u : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) ≠ 0 := by
      intro h
      have hz : e.symm u = 0 := Subtype.ext h
      apply hu
      calc
        u = e (e.symm u) := (e.apply_symm_apply u).symm
        _ = e 0 := congrArg e hz
        _ = 0 := e.map_zero
    have h := weil_chart_negative_positive d r hr hnorm (e.symm u)
      (Module.End.mem_eigenspace_iff.mp (heig (e.symm u).property))
      (hpos (e.symm u) (e.symm u).property hne)
    simpa only [hupper, hlower] using h
  · have hframe (i : Fin n) : (e.symm (Pi.single i 1) : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n))) =
        weil_period_eigen r (-1) (Sum.inl i) +
          ∑ j : Fin n, A j i • weil_period_eigen r (-1) (Sum.inr j) := by
      simpa [Pi.single_apply, Matrix.mulVec] using hrec (Pi.single i 1)
    have hb := congrArg (Submodule.map F.subtype)
      ((Pi.basisFun ℂ (Fin n)).map e.symm).span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      ← Set.range_comp] at hb
    have hfun : (F.subtype ∘ ((Pi.basisFun ℂ (Fin n)).map e.symm)) =
        (fun i => weil_period_eigen r (-1) (Sum.inl i) +
          ∑ j : Fin n, A j i • weil_period_eigen r (-1) (Sum.inr j)) := by
      funext i
      simpa only [Function.comp_apply, Module.Basis.map_apply,
        Pi.basisFun_apply, Submodule.subtype_apply] using hframe i
    rw [hfun] at hb
    exact hb.symm

#print axioms weil_chart_negative_plane_graph

end HodgeLean.Foundations.Program
