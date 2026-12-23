module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannBridgeProofs

/-! # The numerical step for the fixed-polynomial Hilbert locus

Implication from an admissible binomial expansion and a next-degree quotient rank
bound to postulation and recovery of the original kernel after saturation.
The conclusion realizes the original kernel by a saturated ideal over ℂ.
The scheme ideal on the Grassmannian is outside this scope.
-/

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- The ideal span of a degree kernel is homogeneous and has the expected two graded pieces.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, proof of Theorem 5.1. -/
theorem degreeKernelSpan_equations (n D : ℕ)
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)) :
    let J := Ideal.span (K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype : Set _)
    J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      equationSpace n J D = K ∧
      equationSpace n J (D + 1) =
        (homogeneousSubmodule (Fin (n + 1)) ℂ 1 *
          K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype).comap
            (homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1)).subtype :=
  degreeKernelSpan_equations_aux n D K

example (n D : ℕ)
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)) :
    let J := Ideal.span (K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype : Set _)
    J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      equationSpace n J D = K ∧
      equationSpace n J (D + 1) =
        (homogeneousSubmodule (Fin (n + 1)) ℂ 1 *
          K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype).comap
            (homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1)).subtype :=
  degreeKernelSpan_equations n D K

/-- An admissible lower bound in the next degree forces maximal growth and persistence
for a homogeneous ideal generated in degrees at most `D`.
Source: Macaulay, Some Properties of Enumeration in the Theory of Modular Systems (1927),
and Gotzmann, Math. Z. 158 (1978), 61–70. -/
theorem hilbertFunction_eq_of_gotzmann_growth (n D s : ℕ) (P : Polynomial ℚ)
    (a : Fin s → ℕ) (ha : Antitone a) (hD : s ≤ D) (hpos : 0 < D)
    (hP : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ d ≤ D, f.IsHomogeneous d})
    (hstart : quotientHilbertFunction n J D = gotzmannExpansionValue a D)
    (hnext : gotzmannExpansionValue a (D + 1) ≤ quotientHilbertFunction n J (D + 1)) :
    ∀ d ≥ D, (quotientHilbertFunction n J d : ℚ) = P.eval (d : ℚ) :=
  hilbertFunction_eq_of_gotzmann_growth_aux n D s P a ha hD hpos hP J hhom hgen hstart hnext

example (n D s : ℕ) (P : Polynomial ℚ)
    (a : Fin s → ℕ) (ha : Antitone a) (hD : s ≤ D) (hpos : 0 < D)
    (hP : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ d ≤ D, f.IsHomogeneous d})
    (hstart : quotientHilbertFunction n J D = gotzmannExpansionValue a D)
    (hnext : gotzmannExpansionValue a (D + 1) ≤ quotientHilbertFunction n J (D + 1)) :
    ∀ d ≥ D, (quotientHilbertFunction n J d : ℚ) = P.eval (d : ℚ) :=
  hilbertFunction_eq_of_gotzmann_growth n D s P a ha hD hpos hP J hhom hgen hstart hnext

/-- Saturation preserves the chosen equation space when both degree ranks equal the
polynomial value. The uniform postulation hypothesis supplies the saturated rank.
Source: Hartshorne, Algebraic Geometry, II.5; Nitsure, Construction of Hilbert
and Quot Schemes, §§2 and 5. -/
theorem saturation_equationSpace_eq_of_postulation (n D : ℕ) (P : Polynomial ℚ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hP : ∀ d ≥ D, (quotientHilbertFunction n J d : ℚ) = P.eval (d : ℚ))
    (hpost : ∀ I : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (quotientHilbertFunction n I.ideal D : ℚ) = P.eval (D : ℚ)) :
    (∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction n (irrelevantSaturation n J) d : ℚ) = P.eval (d : ℚ)) ∧
      equationSpace n (irrelevantSaturation n J) D = equationSpace n J D :=
  saturation_equationSpace_eq_of_postulation_aux n D P J hhom hP hpost

example (n D : ℕ) (P : Polynomial ℚ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hP : ∀ d ≥ D, (quotientHilbertFunction n J d : ℚ) = P.eval (d : ℚ))
    (hpost : ∀ I : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (quotientHilbertFunction n I.ideal D : ℚ) = P.eval (D : ℚ)) :
    (∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction n (irrelevantSaturation n J) d : ℚ) = P.eval (d : ℚ)) ∧
      equationSpace n (irrelevantSaturation n J) D = equationSpace n J D :=
  saturation_equationSpace_eq_of_postulation n D P J hhom hP hpost

/-- Realize the prescribed degree kernel by saturating its ideal span after
maximal growth in the variable-product quotient.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, proof of
Theorem 5.1; Gotzmann, Math. Z. 158 (1978), 61–70. -/
theorem degreeKernel_realized_of_gotzmann_growth
    (n D k s r : ℕ) (P : Polynomial ℚ)
    (a : Fin r → ℕ) (ha : Antitone a) (hD : r ≤ D) (hpos : 0 < D)
    (hP : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ))
    (hk : k = gotzmannExpansionValue a D)
    (hs : s = gotzmannExpansionValue a (D + 1))
    (hpost : ∀ I : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (quotientHilbertFunction n I.ideal D : ℚ) = P.eval (D : ℚ))
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D))
    (hstart : Module.finrank ℂ (_ ⧸ K) = k)
    (hnext : s ≤ Module.finrank ℂ
      (_ ⧸ (⨆ j : Fin (n + 1),
        K.map (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)))) :
    ∃ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
      equationSpace n I.ideal D = K :=
  degreeKernel_realized_of_gotzmann_growth_aux n D k s r P a ha hD hpos hP hk hs hpost K hstart hnext

example
    (n D k s r : ℕ) (P : Polynomial ℚ)
    (a : Fin r → ℕ) (ha : Antitone a) (hD : r ≤ D) (hpos : 0 < D)
    (hP : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ))
    (hk : k = gotzmannExpansionValue a D)
    (hs : s = gotzmannExpansionValue a (D + 1))
    (hpost : ∀ I : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (quotientHilbertFunction n I.ideal D : ℚ) = P.eval (D : ℚ)) :
    ∀ (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)),
      Module.finrank ℂ (_ ⧸ K) = k →
      (s ≤ Module.finrank ℂ
        (_ ⧸ (⨆ j : Fin (n + 1), K.map (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)))) →
      ∃ I : SaturatedIdeal n, (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
        equationSpace n I.ideal D = K :=
  degreeKernel_realized_of_gotzmann_growth n D k s r P a ha hD hpos hP hk hs hpost

-- The exponent i indexes x₀^i x₁^(d-i). Both exponents must be below two
-- for the monomial to survive in the quotient by (x₀², x₁²).
example :
    ((Finset.range 3).filter (fun i => i < 2 ∧ 2 - i < 2)).card =
      gotzmannExpansionValue (fun _ : Fin 1 => 0) 2 ∧
    ¬ gotzmannExpansionValue (fun _ : Fin 1 => 0) 3 ≤
      ((Finset.range 4).filter (fun i => i < 2 ∧ 3 - i < 2)).card := by
  decide

end HodgeLean.Foundations.Library.Hilbert
