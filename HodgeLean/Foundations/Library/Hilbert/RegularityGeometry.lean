module

public import HodgeLean.Foundations.Library.Hilbert.UniformInduction
public import HodgeLean.Foundations.Library.Hilbert.PostulationSteps
public import HodgeLean.Foundations.Library.Hilbert.RegularityMultiplication
public import HodgeLean.Foundations.Library.Hilbert.LineMultiplication
public import HodgeLean.Foundations.Library.Hilbert.SectionMultiplication
public import HodgeLean.Foundations.Library.Hilbert.SaturatedPoint
public import HodgeLean.Foundations.Library.Hilbert.CechVanishing
public import HodgeLean.Foundations.Library.Hilbert.MumfordDescent
public import HodgeLean.Foundations.Library.Hilbert.SaturatedEquations
public import HodgeLean.Foundations.Library.Hilbert.PolynomialValues

@[expose] public section

/-! # The remaining geometric steps in uniform generation

Open: uniform native Čech regularity, generation from regularity, and postulation.
The inputs below are actual homogeneous ideals and actual native fraction complexes.
No proposition abbreviating a milestone or a proof conclusion is introduced.
-/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Open: uniform Castelnuovo–Mumford regularity in the actual native Čech complex.
The polynomial in the input is that of the coordinate quotient. The ideal-sheaf
polynomial used in Mumford's induction is the ambient polynomial minus this polynomial.
Source: Nitsure, Construction of Hilbert and Quot Schemes, Theorem 2.3 and its proof,
applied to the ideal subsheaf of O; Mumford, Lectures on Curves on an Algebraic Surface,
Lecture 14. The checked individual vanishing and numerical descent are reusable inputs. -/
theorem uniform_native_regularity_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ m : ℕ, ∀ I : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) →
      (∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
        b.1 * a ∈ I) → a ∈ I) →
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
          (I.restrictScalars ℂ).comap
            (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) : ℚ) = P.eval (d : ℚ)) →
      ∀ i : ℕ, 0 < i →
        Subsingleton (GradedModule.H ((idealCechModule n I).shift ((m : ℤ) - i)) i) := by
  induction n generalizing P with
  | zero =>
    refine ⟨0, fun I _ _ _ i hi => ?_⟩
    exact GradedModule.subsingleton_cohomology_of_lt _ hi
  | succ n ih =>
    by_cases hPzero : P = 0
    · subst P
      refine ⟨n + 1, fun I _ hsat hpoly i hi => ?_⟩
      have hI : I = ⊤ := saturated_eq_top_of_eventual_zero (n + 1) I hsat (by
        simpa only [Polynomial.eval_zero] using hpoly)
      rw [hI, idealCechModule_top]
      by_cases hn : n + 1 < i
      · exact GradedModule.subsingleton_cohomology_of_lt _ hn
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
        exact free_cech_subsingleton_of_nonneg (n + 1) _ (by omega) j
    · obtain ⟨m, hm⟩ := uniform_regularity_induction n P (fun Q => by
        obtain ⟨r, hr⟩ := ih Q
        exact ⟨r, fun J hJ => hr J.ideal J.homogeneous J.saturated hJ⟩)
      exact ⟨m, fun I hhom hsat hP => hm ⟨I, hhom, hsat⟩ hP⟩

/-- Open: native Čech regularity gives a homogeneous generation bound. Saturation
is needed to identify ideal equations with the global sections of the ideal sheaf.
Source: Nitsure, Lemma 2.1(a),(c), and §5; Mumford, Lecture 14. -/
theorem native_regularity_generates_aux (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H ((idealCechModule n I).shift ((m : ℤ) - i)) i)) :
    I = Ideal.span {a | a ∈ I ∧ ∃ d ≤ m, a.IsHomogeneous d} := by
  by_cases hbot : I = ⊥
  · subst I
    exact le_antisymm bot_le (Ideal.span_le.mpr fun _ ha => ha.1)
  by_cases htop : I = ⊤
  · subst I
    symm
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.subset_span ⟨Submodule.mem_top, 0, Nat.zero_le m,
      isHomogeneous_one (Fin (n + 1)) ℂ⟩
  · cases n with
    | zero =>
      rcases saturated_one_variable_eq_bot_or_top I hhom hsat with h | h
      · exact (hbot h).elim
      · exact (htop h).elim
    | succ n =>
      cases n with
      | zero =>
        exact line_ideal_generation_of_H1 I hhom hsat m (hreg 1 (by omega))
      | succ n =>
        apply generation_of_successive_equation_mul (n + 1 + 1) I hhom m
        intro d hd
        apply equation_mul_of_global_surjective (n + 1 + 1) I hsat d (by omega)
        exact regularity_global_multiplication_aux n (idealCechModule (n + 1 + 1) I)
          m hreg d hd

/-- Open: native Čech regularity forces the coordinate Hilbert function to agree
with its eventual polynomial throughout the stated range. This needs the actual
ideal/quotient sequence and the polynomial/global-section comparison.
Source: Nitsure, Lemma 2.1(b),(c), §2 and §5; Hartshorne, Algebraic Geometry, III.5. -/
theorem native_regularity_postulation_aux (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H ((idealCechModule n I).shift ((m : ℤ) - i)) i))
    (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
        (I.restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) : ℚ) = P.eval (d : ℚ)) :
    ∀ d ≥ m,
      (Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
        (I.restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) : ℚ) = P.eval (d : ℚ) := by
  by_cases htop : I = ⊤
  · subst I
    have hzero : ∀ d, Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
        ((⊤ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)).restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) = 0 := by
      intro d
      have hK : ((⊤ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)).restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype = ⊤ := by
        ext a
        exact Iff.rfl
      rw [hK]
      exact Module.finrank_zero_of_subsingleton
    obtain ⟨d₀, hd₀⟩ := hP
    have hp : P = 0 := polynomial_eq_of_eventual_nat_eval_eq P 0 d₀ (by
      intro d hd
      rw [← hd₀ d hd, hzero d, Nat.cast_zero, Polynomial.eval_zero])
    intro d _
    rw [hzero d, hp, Nat.cast_zero, Polynomial.eval_zero]
  · cases n with
    | zero =>
      intro d _
      exact one_variable_coordinate_postulation I hhom hsat P hP d
    | succ n =>
      intro d hd
      have hp : ∀ k : ℕ, ∀ i : ℕ, 0 < i → Subsingleton
          (GradedModule.H ((idealCechModule (n + 1) I).shift
            (((m + k : ℕ) : ℤ) - i)) i) := by
        intro k
        induction k with
        | zero => simpa only [Nat.add_zero] using hreg
        | succ k ih =>
          simpa only [Nat.add_succ] using
            native_regularity_successor_aux (idealCechModule (n + 1) I) (m + k) ih
      have hvan : ∀ j : ℕ, Subsingleton (GradedModule.H
          ((idealCechModule (n + 1) I).shift (d : ℤ)) (j + 1)) := by
        intro j
        have heq : m + (d + (j + 1) - m) = d + (j + 1) :=
          Nat.add_sub_of_le (by omega)
        have h := hp (d + (j + 1) - m) (j + 1) (by omega)
        rw [heq] at h
        convert h using 1 <;> congr 2 <;> omega
      have heuler := native_ideal_euler_polynomial_aux (n + 1)
        ⟨I, hhom, hsat⟩ P hP d
      have hsum : (∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j *
          (Module.finrank ℂ (GradedModule.H
            ((idealCechModule (n + 1) I).shift (d : ℤ)) (j + 1)) : ℚ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        haveI := hvan j
        rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
      rw [hsum, add_zero] at heuler
      exact heuler.symm

#print axioms uniform_native_regularity_aux
#print axioms native_regularity_generates_aux
#print axioms native_regularity_postulation_aux

end HodgeLean.Foundations.Library.Hilbert
