module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapProofs

@[expose] public section

/-! # Degree slices and the strongly stable initial ideal gap

These targets give the implication from a degree-gap test on a strongly
stable initial slice to degree-bounded generation, via standard grading and
the degree-one relations between monomial generators. The scope is ideals
in complex polynomial rings and gives no Hodge-conjecture or abelian-variety milestone.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannStableGap

/-- The degree-d slice generates all components from degree d onward.
Source: Standard graded truncation, as used in Caviglia and Sbarra, Zero-generic initial ideals, Theorem 2.7. -/
theorem degree_tail_of_bounded_generation (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {f | f ∈ I ∧ ∃ e ≤ d, f.IsHomogeneous e}) :
    ∀ e, d ≤ e →
      equationSpace n (Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d}) e =
        equationSpace n I e :=
  degree_tail_of_bounded_generation_aux n d I hgen

example (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {f | f ∈ I ∧ ∃ e ≤ d, f.IsHomogeneous e}) :
    ∀ e, d ≤ e →
      equationSpace n (Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d}) e =
        equationSpace n I e :=
  degree_tail_of_bounded_generation n d I hgen

/-- The degree-d stable divisors of an exponent are connected by single exchanges.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (linear first syzygies). -/
theorem stable_degree_divisors_connected (n d : ℕ)
    (S : Set (Fin (n + 1) →₀ ℕ))
    (hdegree : ∀ a ∈ S, Finsupp.degree a = d)
    (hstable : ∀ a ∈ S, ∀ i j : Fin (n + 1), i < j → 0 < a j →
      a - Finsupp.single j 1 + Finsupp.single i 1 ∈ S)
    (c a b : Fin (n + 1) →₀ ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (hac : a ≤ c) (hbc : b ≤ c) :
    Relation.EqvGen
      (fun u v : Fin (n + 1) →₀ ℕ =>
        u ∈ S ∧ v ∈ S ∧ u ≤ c ∧ v ≤ c ∧ Finsupp.degree (u ⊔ v) ≤ d + 1)
      a b :=
  stable_degree_divisors_connected_aux n d S hdegree hstable c a b ha hb hac hbc

example (n d : ℕ)
    (S : Set (Fin (n + 1) →₀ ℕ))
    (hdegree : ∀ a ∈ S, Finsupp.degree a = d)
    (hstable : ∀ a ∈ S, ∀ i j : Fin (n + 1), i < j → 0 < a j →
      a - Finsupp.single j 1 + Finsupp.single i 1 ∈ S)
    (c a b : Fin (n + 1) →₀ ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (hac : a ≤ c) (hbc : b ≤ c) :
    Relation.EqvGen
      (fun u v : Fin (n + 1) →₀ ℕ =>
        u ∈ S ∧ v ∈ S ∧ u ≤ c ∧ v ≤ c ∧ Finsupp.degree (u ⊔ v) ≤ d + 1)
      a b :=
  stable_degree_divisors_connected n d S hdegree hstable c a b ha hb hac hbc

/-- A degree-d generated ideal with a stable initial slice and no next-degree gap has a degree-d generated initial ideal.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (Buchberger criterion). -/
theorem initialIdeal_eq_degree_span_of_stable_gap (n d : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d})
    (hstable : ∀ a : Fin (n + 1) →₀ ℕ,
      a.degree = d → monomial a (1 : ℂ) ∈ GotzmannInitialIdeal.initialIdeal m I →
      ∀ i j : Fin (n + 1), i < j → 0 < a j →
        monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈
          GotzmannInitialIdeal.initialIdeal m I) :
    let M := GotzmannInitialIdeal.initialIdeal m I
    let T := Ideal.span {f | f ∈ M ∧ f.IsHomogeneous d}
    equationSpace n T (d + 1) = equationSpace n M (d + 1) → M = T :=
  initialIdeal_eq_degree_span_of_stable_gap_aux n d m I hhom hgen hstable

example (n d : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d})
    (hstable : ∀ a : Fin (n + 1) →₀ ℕ,
      a.degree = d → monomial a (1 : ℂ) ∈ GotzmannInitialIdeal.initialIdeal m I →
      ∀ i j : Fin (n + 1), i < j → 0 < a j →
        monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈
          GotzmannInitialIdeal.initialIdeal m I) :
    let M := GotzmannInitialIdeal.initialIdeal m I
    let T := Ideal.span {f | f ∈ M ∧ f.IsHomogeneous d}
    equationSpace n T (d + 1) = equationSpace n M (d + 1) → M = T :=
  initialIdeal_eq_degree_span_of_stable_gap n d m I hhom hgen hstable

end HodgeLean.Foundations.Library.Hilbert.GotzmannStableGap
