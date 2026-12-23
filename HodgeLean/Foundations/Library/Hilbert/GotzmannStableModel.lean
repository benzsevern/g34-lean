module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannStableModelProofs

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Stable initial models for Gotzmann growth

Implication from maximal growth to a bounded stable initial model, and from
bounded generation to the successor rule for its standard slices. The colex
successor rule supplies the comparison family for iteration.
-/

/-- At maximal growth the crystallization argument gives a strongly stable initial
ideal with the original Hilbert function and generation bound.
Source: M. Green, Generic Initial Ideals, Six Lectures on Commutative Algebra (1998),
Theorem 1.27 and Corollary 2.28; GotzmannCrystallizationProofs in this library. -/
theorem exists_strongly_stable_initialModel_of_gotzmann_growth (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ t ≤ d, f.IsHomogeneous t})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    ∃ g : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ,
      (∀ t f, f.IsHomogeneous t → (g f).IsHomogeneous t) ∧
      let M := GotzmannInitialIdeal.initialIdeal MonomialOrder.lex (J.map g.toRingHom)
      (∀ m : Fin (n + 1) →₀ ℕ, monomial m (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < m j →
          monomial (m - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t} ∧
      ∀ q, quotientHilbertFunction n M q = quotientHilbertFunction n J q :=
  exists_strongly_stable_initialModel_of_gotzmann_growth_aux n d s a ha hs hd J hhom hgen hstart hnext

example (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ t ≤ d, f.IsHomogeneous t})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    ∃ g : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ,
      (∀ t f, f.IsHomogeneous t → (g f).IsHomogeneous t) ∧
      let M := GotzmannInitialIdeal.initialIdeal MonomialOrder.lex (J.map g.toRingHom)
      (∀ m : Fin (n + 1) →₀ ℕ, monomial m (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < m j →
          monomial (m - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t} ∧
      ∀ q, quotientHilbertFunction n M q = quotientHilbertFunction n J q :=
  exists_strongly_stable_initialModel_of_gotzmann_growth n d s a ha hs hd J hhom hgen hstart hnext

/-- The standard slice of a bounded, strongly stable initial ideal counts the
quotient, is downward stable for reversed ranks, and gives the next slice by successors.
Source: GotzmannInitialIdeal.initialIdeal_degree_quotient_basis_aux and
GotzmannCrystallizationProofs.homogeneous_span_eq_monomial_span in this library. -/
theorem standardMonomialSlice_data_of_stable_initialIdeal (n d q : ℕ) (hq : d ≤ q)
    (e : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
    (hrev : ∀ i j, e i < e j → j < i)
    (m : MonomialOrder (Fin (n + 1)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hstable : let M := GotzmannInitialIdeal.initialIdeal m I
      ∀ u : Fin (n + 1) →₀ ℕ, monomial u (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < u j →
          monomial (u - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M)
    (hgen : let M := GotzmannInitialIdeal.initialIdeal m I
      M = Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t}) :
    let M := GotzmannInitialIdeal.initialIdeal m I
    let B := standardMonomialSlice M q
    (∀ u ∈ B, u.degree = q) ∧
      B.card = quotientHilbertFunction n M q ∧
      IsMonomialDownwardStable e B ∧
      standardMonomialSlice M (q + 1) = monomialColexSuccessors q B :=
  standardMonomialSlice_data_of_stable_initialIdeal_aux n d q hq e hrev m I hI hstable hgen

example (n d q : ℕ) (hq : d ≤ q)
    (e : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
    (hrev : ∀ i j, e i < e j → j < i)
    (m : MonomialOrder (Fin (n + 1)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hstable : let M := GotzmannInitialIdeal.initialIdeal m I
      ∀ u : Fin (n + 1) →₀ ℕ, monomial u (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < u j →
          monomial (u - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M)
    (hgen : let M := GotzmannInitialIdeal.initialIdeal m I
      M = Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t}) :
    let M := GotzmannInitialIdeal.initialIdeal m I
    let B := standardMonomialSlice M q
    (∀ u ∈ B, u.degree = q) ∧
      B.card = quotientHilbertFunction n M q ∧
      IsMonomialDownwardStable e B ∧
      standardMonomialSlice M (q + 1) = monomialColexSuccessors q B :=
  standardMonomialSlice_data_of_stable_initialIdeal n d q hq e hrev m I hI hstable hgen

/-- A colex initial slice is downward stable, and its successor slice is colex initial.
Source: Clements and Lindström, A generalization of a combinatorial theorem of Macaulay,
J. Combinatorial Theory 7 (1969), 230–238, the segment and upper-shadow operators. -/
theorem monomialColexInitial_stable_succ {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (q : ℕ) (L : Finset (σ →₀ ℕ))
    (hdeg : ∀ u ∈ L, u.degree = q) (hinit : IsMonomialColexInitial e q L) :
    IsMonomialDownwardStable e L ∧
      IsMonomialColexInitial e (q + 1) (monomialColexSuccessors q L) :=
  monomialColexInitial_stable_succ_aux e q L hdeg hinit

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (q : ℕ) (L : Finset (σ →₀ ℕ))
    (hdeg : ∀ u ∈ L, u.degree = q) (hinit : IsMonomialColexInitial e q L) :
    IsMonomialDownwardStable e L ∧
      IsMonomialColexInitial e (q + 1) (monomialColexSuccessors q L) :=
  monomialColexInitial_stable_succ e q L hdeg hinit

end HodgeLean.Foundations.Library.Hilbert
