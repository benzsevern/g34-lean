module

public import HodgeLean.Foundations.Library.Hilbert.CommonHilbertDegreeProofs

@[expose] public section

/-! # Common Hilbert degree and consecutive quotient ranks

Implication from a realized eventual Hilbert polynomial to a uniform degree
and natural quotient ranks in two consecutive degrees. The scope is
saturated homogeneous ideals over ℂ with that polynomial.
-/

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- All saturated homogeneous ideals with the realized polynomial share
a common generation and postulation degree at least `m`. Their coordinate
quotients have the same natural ranks in that degree and its successor.
Source: uniform_generation_aux, via uniform_native_regularity_aux,
native_regularity_generates_aux and native_regularity_postulation_aux. -/
theorem exists_common_hilbert_degree (n : ℕ) (P : Polynomial ℚ) (m : ℕ)
    (hP : ∃ I : SaturatedIdeal n, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∃ D r s : ℕ, m ≤ D ∧
      (r : ℚ) = P.eval (D : ℚ) ∧
      (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) ∧
      ∀ I : SaturatedIdeal n,
        (∃ d₀ : ℕ, ∀ d ≥ d₀,
          (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
        I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ D, a.IsHomogeneous d} ∧
        quotientHilbertFunction n I.ideal D = r ∧
        quotientHilbertFunction n I.ideal (D + 1) = s ∧
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) :=
  exists_common_hilbert_degree_aux n P m hP

example :
    ∃ D : ℕ, 3 ≤ D ∧
      ∀ I : SaturatedIdeal 1,
        (∃ d₀ : ℕ, ∀ d ≥ d₀,
          (quotientHilbertFunction 1 I.ideal d : ℚ) = (d : ℚ) + 1) →
        quotientHilbertFunction 1 I.ideal D = D + 1 ∧
        quotientHilbertFunction 1 I.ideal (D + 1) = D + 2 := by
  classical
  let I₀ : SaturatedIdeal 1 :=
    { ideal := ⊥
      homogeneous := Ideal.IsHomogeneous.bot (homogeneousSubmodule (Fin 2) ℂ)
      saturated := by
        rintro a ⟨d, hd⟩
        have h := hd ⟨X (0 : Fin 2) ^ d, isHomogeneous_X_pow 0 d⟩
        change X (0 : Fin 2) ^ d * a = 0 at h
        change a = 0
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (X_ne_zero _)) }
  have hrank (d : ℕ) : quotientHilbertFunction 1 I₀.ideal d = d + 1 := by
    let E := {e : Fin 2 →₀ ℕ | e.degree = d}
    have hsum (e : E) : e.val 0 + e.val 1 = d := by
      have hdegree : e.val.degree = d := e.property
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdegree
    let exponents : Fin (d + 1) ≃ E :=
      { toFun := fun i => ⟨Finsupp.equivFunOnFinite.symm ![i.val, d - i.val], by
          change (Finsupp.equivFunOnFinite.symm ![i.val, d - i.val]).degree = d
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
          change i.val + (d - i.val) = d
          omega⟩
        invFun := fun e => ⟨e.val 0, by have := hsum e; omega⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := by
          intro e
          apply Subtype.ext
          apply Finsupp.ext
          intro j
          fin_cases j
          · rfl
          · change d - e.val 0 = e.val 1
            have := hsum e
            omega }
    haveI : Module.Finite ℂ (homogeneousSubmodule (Fin 2) ℂ d) :=
      Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin 2) (R := ℂ) d)
    change quotientHilbertFunction 1 ⊥ d = d + 1
    unfold quotientHilbertFunction
    rw [equationSpace_bot]
    have hquot := Submodule.finrank_quotient_add_finrank
      (⊥ : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ d))
    rw [finrank_bot, Nat.add_zero] at hquot
    rw [hquot, homogeneousSubmodule_eq_finsupp_supported]
    exact (Module.finrank_eq_card_basis
      ((basisRestrictSupport ℂ E).reindex exponents.symm)).trans (Fintype.card_fin _)
  have hP : ∃ I : SaturatedIdeal 1, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction 1 I.ideal d : ℚ) =
        (Polynomial.X + 1 : Polynomial ℚ).eval (d : ℚ) := by
    refine ⟨I₀, 0, fun d _ => ?_⟩
    simp only [hrank, Nat.cast_add, Nat.cast_one, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
  obtain ⟨D, r, s, hD, hR, hS, hcommon⟩ :=
    exists_common_hilbert_degree 1 (Polynomial.X + 1) 3 hP
  refine ⟨D, hD, fun I hI => ?_⟩
  have hI' : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction 1 I.ideal d : ℚ) =
        (Polynomial.X + 1 : Polynomial ℚ).eval (d : ℚ) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hI
  obtain ⟨_, hD₀, hD₁, _⟩ := hcommon I hI'
  refine ⟨hD₀.trans ?_, hD₁.trans ?_⟩
  · apply Nat.cast_injective (R := ℚ)
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_add, Nat.cast_one] using hR
  · have hs : s = (D + 1) + 1 := by
      apply Nat.cast_injective (R := ℚ)
      simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one] using hS
    exact hs

end HodgeLean.Foundations.Library.Hilbert
