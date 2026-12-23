module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannSupportComparisonProofs
public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexStepsDefs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Variable restrictions in Gotzmann growth

Implication from downward stability and equal degree-slice cardinalities to
a componentwise comparison with the colex initial segment. Downward stability
also gives a formula for the successor tail at each rank. Both statements concern
finite monomial families. The stable-model transport to ideals is deferred.
-/

/-- A colex initial segment dominates the support-tail counts of a downward stable family
of the same size.
Source: Bigatti, Upper bounds for the Betti numbers of a given Hilbert function,
Comm. Algebra 21 (1993), 2317–2334, Theorem 2.1. -/
theorem card_monomialSupportTail_le_of_colexInitial {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B L : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hL : ∀ m ∈ L, m.degree = d)
    (hstable : IsMonomialDownwardStable e B) (hinit : IsMonomialColexInitial e d L)
    (hcard : L.card = B.card) (i : σ) :
    (monomialSupportTail e B i).card ≤ (monomialSupportTail e L i).card :=
  card_monomialSupportTail_le_of_colexInitial_aux e d B L hB hL hstable hinit hcard i

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ))
    (d : ℕ) (B L : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hL : ∀ m ∈ L, m.degree = d)
    (hstable : IsMonomialDownwardStable e B) (hinit : IsMonomialColexInitial e d L)
    (hcard : L.card = B.card) (i : σ) :
    (monomialSupportTail e B i).card ≤ (monomialSupportTail e L i).card :=
  card_monomialSupportTail_le_of_colexInitial e d B L hB hL hstable hinit hcard i

/-- Count successors above a rank by their unique least occupied variable.
Source: Bigatti, Upper bounds for the Betti numbers of a given Hilbert function,
Comm. Algebra 21 (1993), 2317–2334, Proposition 1.3(i), with ranks reversed. -/
theorem card_monomialSuccessorTail_eq_sum {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hstable : IsMonomialDownwardStable e B) (i : σ) :
    (monomialSupportTail e (monomialColexSuccessors d B) i).card =
      ∑ j ∈ (Finset.univ.filter fun j => e i ≤ e j), (monomialSupportTail e B j).card :=
  card_monomialSuccessorTail_eq_sum_aux e d B hB hstable i

open scoped Classical in
example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ))
    (x₀ x₁ x₂ : σ) (h01 : e x₀ < e x₁)
    (B : Finset (σ →₀ ℕ))
    (hfamily : B = {Finsupp.single x₀ 2, Finsupp.single x₀ 1 + Finsupp.single x₁ 1,
      Finsupp.single x₀ 1 + Finsupp.single x₂ 1})
    (hB : ∀ m ∈ B, m.degree = 2) (hstable : IsMonomialDownwardStable e B) :
    (monomialSupportTail e (monomialColexSuccessors 2 B) x₁).card = 0 := by
  classical
  rw [card_monomialSuccessorTail_eq_sum e 2 B hB hstable x₁]
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hmB, htail⟩ := Finset.mem_filter.mp hm
  have hpos : m x₀ ≠ 0 := by
    rw [hfamily, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmB
    rcases hmB with rfl | rfl | rfl <;>
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] <;> omega
  exact (not_le_of_gt h01) (((Finset.mem_filter.mp hj).2).trans
    (htail x₀ (Finsupp.mem_support_iff.mpr hpos)))

end HodgeLean.Foundations.Library.Hilbert
