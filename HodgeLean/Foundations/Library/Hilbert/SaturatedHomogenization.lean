module
-- shake: keep-all

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-! # Homogenization of a saturated polynomial ideal (H-hilb U5, body V1, Stacks 053E)

PAPER: weil-qsqrt3-v1.5.tex l.357. Paper silent; Stacks Project Tag 053E (More on Algebra,
Lemma 15.26.6, checked against source) reduces to the graded case through the homogenization of
Algebra, Lemma 10.57.10, citation not checked against the text.

* `homogenization_of_saturated`: an ideal of `A[x₁, …, xₙ]` saturated for the nonzerodivisors of
  `A` is the dehomogenization of a saturated homogeneous ideal of `A[x₀, …, xₙ]`.

Used to reduce Stacks 053E (`valuationRing_finitePresentation_of_flat`) to its homogeneous case.
-/

@[expose] public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- Homogenization of a saturated ideal: an ideal `I` of `A[x₁, …, xₙ]` saturated with respect to
the nonzerodivisors of `A` is the dehomogenization (`x₀ ↦ 1`) of a homogeneous ideal of
`A[x₀, …, xₙ]` that is again saturated. The ideal is spanned by the homogeneous polynomials whose
dehomogenization lies in `I`.
Source: Stacks Project (2026 online version), Tag 00JR (Algebra, Lemma 10.57.10: a finite type
algebra is a degree-zero localization of a finitely generated graded algebra; the homogenization
step), citation not checked against the text. -/
theorem homogenization_of_saturated (A : Type u) [CommRing A] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) A))
    (hI : ∀ a ∈ nonZeroDivisors A, ∀ p, C a * p ∈ I → p ∈ I) :
    ∃ H : Ideal (MvPolynomial (Fin (n + 1)) A),
      (∀ p ∈ H, ∀ d, homogeneousComponent d p ∈ H) ∧
      (∀ a ∈ nonZeroDivisors A, ∀ p, C a * p ∈ H → p ∈ H) ∧
      H.map (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) A)) = I := by
  classical
  set ψ : MvPolynomial (Fin (n + 1)) A →ₐ[A] MvPolynomial (Fin n) A :=
    aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) A) with hψ
  let S : Set (MvPolynomial (Fin (n + 1)) A) := {q | (∃ d, q.IsHomogeneous d) ∧ ψ q ∈ I}
  have hle : (Ideal.span S).map ψ ≤ I := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro q hq
    exact hq.2
  have hψI : ∀ q ∈ Ideal.span S, ψ q ∈ I := fun q hq => hle (Ideal.mem_map_of_mem ψ hq)
  have hhom : (Ideal.span S).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) A) :=
    Ideal.homogeneous_span _ S (fun q hq => by
      obtain ⟨⟨d, hd⟩, -⟩ := hq
      exact ⟨d, (mem_homogeneousSubmodule d q).mpr hd⟩)
  refine ⟨Ideal.span S, fun p hp d => homogeneousComponent_mem_of_mem hhom hp d, ?_, ?_⟩
  · intro a ha p hp
    rw [mem_iff_homogeneousComponent_mem hhom]
    intro d
    have h1 : homogeneousComponent d (C a * p) ∈ Ideal.span S :=
      homogeneousComponent_mem_of_mem hhom hp d
    rw [homogeneousComponent_C_mul] at h1
    have h2 := hψI _ h1
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h2
    exact Ideal.subset_span ⟨⟨d, homogeneousComponent_isHomogeneous d p⟩, hI a ha _ h2⟩
  · refine le_antisymm hle ?_
    intro f hf
    let q : MvPolynomial (Fin (n + 1)) A := ∑ k ∈ Finset.range (f.totalDegree + 1),
      X 0 ^ (f.totalDegree - k) * rename Fin.succ (homogeneousComponent k f)
    have hq_hom : q.IsHomogeneous f.totalDegree := by
      apply IsHomogeneous.sum
      intro k hk
      have hk' : f.totalDegree - k + k = f.totalDegree :=
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hmul := (isHomogeneous_X_pow (R := A) (0 : Fin (n + 1)) (f.totalDegree - k)).mul
        ((homogeneousComponent_isHomogeneous k f).rename_isHomogeneous (f := Fin.succ))
      rwa [hk'] at hmul
    have hψq : ψ q = f := by
      have hcomp : (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) A) ∘ Fin.succ = X := by
        funext i
        simp
      simp only [q, hψ, map_sum, map_mul, map_pow, aeval_X, Fin.cons_zero, one_pow, one_mul,
        aeval_rename, hcomp, aeval_X_left_apply]
      exact sum_homogeneousComponent f
    have hqI : ψ q ∈ I := by rw [hψq]; exact hf
    rw [← hψq]
    exact Ideal.mem_map_of_mem ψ (Ideal.subset_span ⟨⟨f.totalDegree, hq_hom⟩, hqI⟩)

#print axioms homogenization_of_saturated

end HodgeLean.Foundations.Library.Hilbert
