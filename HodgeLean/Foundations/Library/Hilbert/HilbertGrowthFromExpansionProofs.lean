module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannBridge
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocusDefs

@[expose] public section

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

theorem growth_of_bounded_gotzmann_expansions_aux
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hExpansion : ∀ (n : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) →
      ∃ (r : ℕ) (a : Fin r → ℕ), Antitone a ∧
        max 1 r ≤ minimumDegree n P ∧
        ∀ d ≥ minimumDegree n P, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ)) :
    ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K := by
  intro n D k s P hP hD hk hs hpost K hstart hnext
  obtain ⟨r, a, ha, hbound, heval⟩ := hExpansion n P hP
  have hr : r ≤ D := ((le_max_right 1 r).trans hbound).trans hD
  have hpos : 0 < D := ((le_max_left 1 r).trans hbound).trans hD
  have hEvalD : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ) :=
    fun d hd => heval d (hD.trans hd)
  have hk' : k = gotzmannExpansionValue a D :=
    Nat.cast_injective (R := ℚ) (hk.trans (hEvalD D le_rfl).symm)
  have hs' : s = gotzmannExpansionValue a (D + 1) :=
    Nat.cast_injective (R := ℚ) (hs.trans (hEvalD (D + 1) (Nat.le_succ D)).symm)
  unfold nextDegreeProducts at hnext
  exact degreeKernel_realized_of_gotzmann_growth n D k s r P a ha hr hpos
    hEvalD hk' hs' (fun I hI => hpost I hI D le_rfl) K hstart hnext

end HodgeLean.Foundations.Library.Hilbert
