module

public import HodgeLean.Foundations.Library.Hilbert.EquationGeneration
public import HodgeLean.Foundations.Library.Hilbert.PolynomialValues

@[expose] public section

/-! # Saturated homogeneous ideals of a projective point -/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the degree-d homogeneous space in one variable is spanned by its d-th power.
Source: Nitsure, §2, the n = 0 base of the regularity induction. -/
theorem one_variable_degree_span (d : ℕ) :
    homogeneousSubmodule (Fin 1) ℂ d = Submodule.span ℂ {(X (0 : Fin 1)) ^ d} := by
  have hX : Set.range (X : Fin 1 → MvPolynomial (Fin 1) ℂ) = {X (0 : Fin 1)} := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg X (Subsingleton.elim i 0))
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin 1) d,
    homogeneousSubmodule_one_eq_span_X, hX, Submodule.span_pow, Set.singleton_pow]

/-- Checked: a saturated homogeneous ideal in one variable is zero or the
unit ideal. This raw-ideal version can be used below the Hilbert parameter interfaces.
Source: Nitsure §2, the n = 0 base case of Theorem 2.3. -/
theorem saturated_one_variable_eq_bot_or_top
    (I : Ideal (MvPolynomial (Fin 1) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin 1) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin 1) ℂ d,
      b.1 * a ∈ I) → a ∈ I) : I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (homogeneousSubmodule (Fin 1) ℂ) I).mp hhom
  have hnonzero : ∃ b ∈ S, b.1 ≠ 0 := by
    by_contra! hz
    apply hbot
    rw [hS]
    apply bot_unique
    apply Ideal.span_le.mpr
    rintro _ ⟨b, hb, rfl⟩
    exact hz b hb
  obtain ⟨b, hb, hb0⟩ := hnonzero
  obtain ⟨d, hd⟩ := b.2
  have hbI : b.1 ∈ I := hS ▸ Ideal.subset_span ⟨b, hb, rfl⟩
  have ham : b.1 ∈ Submodule.span ℂ {(X (0 : Fin 1)) ^ d} := by
    rw [← one_variable_degree_span]
    exact hd
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ham
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hb0 (hc.symm.trans (zero_smul ℂ _))
  have hs : Submodule.span ℂ {b.1} = homogeneousSubmodule (Fin 1) ℂ d := by
    rw [← hc, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0),
      one_variable_degree_span]
  have hle : homogeneousSubmodule (Fin 1) ℂ d ≤ I.restrictScalars ℂ := by
    rw [← hs]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbI)
  apply (Ideal.eq_top_iff_one _).mpr
  apply hsat 1
  refine ⟨d, fun a => ?_⟩
  have haI : a.1 ∈ I := hle a.2
  simpa only [mul_one] using haI

/-- Checked: the coordinate quotient of a saturated homogeneous ideal in one
variable has a constant Hilbert function, so its eventual polynomial agrees in
all natural degrees. No regularity assumption is needed in ambient dimension zero.
Source: Nitsure §2, the n = 0 base case of Theorem 2.3. -/
theorem one_variable_coordinate_postulation
    (I : Ideal (MvPolynomial (Fin 1) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin 1) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin 1) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (Module.finrank ℂ ((homogeneousSubmodule (Fin 1) ℂ d) ⧸
        (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin 1) ℂ d).subtype) : ℚ)
          = P.eval (d : ℚ)) :
    ∀ d : ℕ,
      (Module.finrank ℂ ((homogeneousSubmodule (Fin 1) ℂ d) ⧸
        (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin 1) ℂ d).subtype) : ℚ)
          = P.eval (d : ℚ) := by
  have hconstant : ∃ c : ℕ, ∀ d,
      Module.finrank ℂ ((homogeneousSubmodule (Fin 1) ℂ d) ⧸
        (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin 1) ℂ d).subtype) = c := by
    rcases saturated_one_variable_eq_bot_or_top I hhom hsat with hbot | htop
    · subst I
      refine ⟨1, fun d => ?_⟩
      haveI : Module.Finite ℂ (homogeneousSubmodule (Fin 1) ℂ d) :=
        Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin 1) (R := ℂ) d)
      have hK : ((⊥ : Ideal (MvPolynomial (Fin 1) ℂ)).restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin 1) ℂ d).subtype = ⊥ := by
        ext a
        change a.1 = 0 ↔ a = 0
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [hK]
      have h := Submodule.finrank_quotient_add_finrank
        (⊥ : Submodule ℂ (homogeneousSubmodule (Fin 1) ℂ d))
      rw [finrank_bot, Nat.add_zero] at h
      rw [h, one_variable_degree_span]
      exact finrank_span_singleton (pow_ne_zero d (X_ne_zero (0 : Fin 1)))
    · subst I
      refine ⟨0, fun d => ?_⟩
      have hK : ((⊤ : Ideal (MvPolynomial (Fin 1) ℂ)).restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin 1) ℂ d).subtype = ⊤ := by
        ext a
        exact Iff.rfl
      rw [hK]
      exact Module.finrank_zero_of_subsingleton
  obtain ⟨c, hc⟩ := hconstant
  obtain ⟨d₀, hd₀⟩ := hP
  have hp : P = Polynomial.C (c : ℚ) :=
    polynomial_eq_of_eventual_nat_eval_eq P (Polynomial.C (c : ℚ)) d₀ (by
      intro d hd
      rw [← hd₀ d hd, hc d, Polynomial.eval_C])
  intro d
  rw [hc d, hp, Polynomial.eval_C]

#print axioms one_variable_coordinate_postulation

#print axioms one_variable_degree_span
#print axioms saturated_one_variable_eq_bot_or_top

end HodgeLean.Foundations.Library.Hilbert
