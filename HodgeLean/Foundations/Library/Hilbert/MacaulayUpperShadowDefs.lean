module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexStepsDefs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- The finite degree slice of multisets on a finite variable set.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the layer Eᵥ. -/
noncomputable def monomialDegreeSlice (σ : Type*) [Fintype σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_eq d).toFinset

example {σ : Type*} [Fintype σ] {d : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ monomialDegreeSlice σ d) : m.degree = d := by
  simpa [monomialDegreeSlice] using hm

example :
    Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ∈ monomialDegreeSlice (Fin 2) 3 := by
  simp [monomialDegreeSlice, map_add, Finsupp.degree_single]

/-- The degree-`d + 1` upper shadow of a degree-`d` multiset family.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the operator P. -/
noncomputable def monomialUpperShadow {σ : Type*} [Fintype σ]
    (d : ℕ) (A : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) := by
  classical
  exact (monomialDegreeSlice σ (d + 1)).filter fun u =>
    ∃ i, 1 ≤ u i ∧ u - Finsupp.single i 1 ∈ A

example {σ : Type*} [Fintype σ] (d : ℕ) :
    monomialUpperShadow d (∅ : Finset (σ →₀ ℕ)) = ∅ := by
  classical
  ext u
  simp [monomialUpperShadow]

example :
    Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2 ∈
      monomialUpperShadow 3 {Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1} := by
  classical
  have hstep : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) +
      Finsupp.single 1 1 = Finsupp.single 0 2 + Finsupp.single 1 2 := by
    rw [add_assoc, ← Finsupp.single_add]
  simp only [monomialUpperShadow, Finset.mem_filter]
  refine ⟨?_, 1, ?_, ?_⟩
  · simp [monomialDegreeSlice, map_add, Finsupp.degree_single]
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne h01]
  · rw [← hstep, add_tsub_cancel_right]
    exact Finset.mem_singleton_self _

end HodgeLean.Foundations.Library.Hilbert
