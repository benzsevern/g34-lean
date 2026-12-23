module

public import HodgeLean.Foundations.Library.Lie.ExponentialOrbitSpanProofs

public section

/-! # A finite exponential chart whose orbit spans

Let a space of complex matrices be spanned by a family of directions, be
stable under conjugation by the real-time exponentials of those directions,
and have no proper commutator-stable subspace. Then the conjugates of one
nonzero element along some finite chart of exponential words span the space.
The chart depends on the element and is not claimed to be bounded in length.
The matrix entries of a chart word and of its inverse are real-analytic.
-/

namespace HodgeLean.Foundations.Library.Lie

/-- A nonzero element has a finite exponential chart whose conjugates span the
whole space, when that space has no proper commutator-stable subspace.
Source: bookkeeping: shown here. Setting: Abdulali, Internat. J. Math. 10 (1999), §§2.5 and 4. -/
theorem exists_expWord_chart_span_eq {ι : Type*} {n : ℕ}
    (𝔤 : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (X : ι → Matrix (Fin n) (Fin n) ℂ)
    (hX : Submodule.span ℂ (Set.range X) = 𝔤)
    (hAd : ∀ i (t : ℝ), ∀ A ∈ 𝔤,
      (g2k_expGL (X i) (t : ℂ)).val * A * (g2k_expGL (X i) (t : ℂ))⁻¹.val ∈ 𝔤)
    (hSimple : ∀ I ≤ 𝔤, (∀ A ∈ 𝔤, ∀ B ∈ I, A * B - B * A ∈ I) → I = ⊥ ∨ I = 𝔤)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : Y ∈ 𝔤) (hY0 : Y ≠ 0) :
    ∃ (m : ℕ) (d : Fin m → ι),
      Submodule.span ℂ (Set.range fun t : Fin m → ℝ =>
        (expWord X (List.ofFn fun i => (d i, t i))).val * Y *
          (expWord X (List.ofFn fun i => (d i, t i)))⁻¹.val) = 𝔤 :=
  ExponentialOrbitSpanProofs.exists_expWord_chart_span_eq_aux 𝔤 X hX hAd hSimple Y hY hY0

/-- The entries of an exponential chart word and of its inverse are
real-analytic in the times.
Source: Mathlib v4.36.0, `NormedSpace.exp_analytic`
(Mathlib/Analysis/Normed/Algebra/Exponential.lean); used for the period
family of Abdulali, Internat. J. Math. 10 (1999), §2.5. -/
theorem expWord_chart_analytic {ι : Type*} {n m : ℕ}
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (d : Fin m → ι) (i j : Fin n) :
    AnalyticOnNhd ℝ (fun t : Fin m → ℝ =>
        (expWord X (List.ofFn fun a => (d a, t a))).val i j) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : Fin m → ℝ =>
        (expWord X (List.ofFn fun a => (d a, t a)))⁻¹.val i j) Set.univ :=
  ExponentialOrbitSpanProofs.expWord_chart_analytic_aux X d i j

example {ι : Type*} {n m : ℕ} (X : ι → Matrix (Fin n) (Fin n) ℂ) (d : Fin m → ι)
    (i j : Fin n) : Continuous fun t : Fin m → ℝ =>
      (expWord X (List.ofFn fun a => (d a, t a))).val i j :=
  continuousOn_univ.mp (expWord_chart_analytic X d i j).1.continuousOn

#print axioms exists_expWord_chart_span_eq
#print axioms expWord_chart_analytic

end HodgeLean.Foundations.Library.Lie
