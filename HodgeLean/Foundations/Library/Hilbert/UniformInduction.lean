module

public import HodgeLean.Foundations.Library.Hilbert.HyperplanePlateau
public import HodgeLean.Foundations.Library.Hilbert.RegularHyperplaneChoice
public import HodgeLean.Foundations.Library.Hilbert.PostulationSteps
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneComparison
public import HodgeLean.Foundations.Library.Hilbert.GenericHyperplane
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneExactness
public import HodgeLean.Foundations.Library.Hilbert.CechVanishing
public import HodgeLean.Foundations.Library.Hilbert.MumfordDescent
public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafSerreVanishing

@[expose] public section

/-! # The geometric and numerical steps of uniform regularity

Checked: the imports provide generic regular hyperplanes, algebraic hyperplane
exactness, individual native Serre vanishing and numerical Mumford descent.
Checked: the H¹ plateau argument and dimension-induction assembly.
Open: saturation comparison and the Euler formula used by the assembly.
No proposition definition abbreviates a regularity claim.
-/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: assembly of the dimension-induction estimate. Restrict to a regular hyperplane,
saturate its ideal and compare ideal sheaves; the lower-dimensional uniform bound
controls the higher rows and the initial H¹ dimension. The finite H¹ bound is
independent of the ideal, not just an individual Serre bound.
Source: Nitsure §2, proof of Theorem 2.3, induction on n and the Euler-characteristic
bound; Mumford, Lecture 14. The hyperplane must be chosen using
exists_regular_nonzero_linearForm, and its ideal comparison uses
idealHyperplaneMap_injective and hyperplaneRestriction_exact. -/
theorem uniform_hyperplane_estimate_aux (n : ℕ) (P : Polynomial ℚ)
    (hlower : ∀ Q : Polynomial ℚ, ∃ r : ℕ, ∀ J : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n J.ideal d : ℚ) = Q.eval (d : ℚ)) →
      ∀ i : ℕ, 0 < i → Subsingleton
        (GradedModule.H ((idealCechModule n J.ideal).shift ((r : ℤ) - i)) i)) :
    ∃ b c : ℕ, ∀ I : SaturatedIdeal (n + 1),
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction (n + 1) I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (∃ v : Fin (n + 1 + 1) → ℂ, v ≠ 0 ∧
        (∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
          a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal) ∧
        ∀ i : ℕ, 0 < i → Subsingleton (GradedModule.H
          ((linearHyperplane (idealCechModule (n + 1) I.ideal) v).shift
            ((b : ℤ) - i)) i)) ∧
      (∀ k i : ℕ, 2 ≤ i → Subsingleton (GradedModule.H
        ((idealCechModule (n + 1) I.ideal).shift (((b + k : ℕ) : ℤ) - i)) i)) ∧
      Module.finrank ℂ (GradedModule.H
        ((idealCechModule (n + 1) I.ideal).shift ((b : ℤ) - 1)) 1) ≤ c := by
  classical
  obtain ⟨r, hr⟩ := hlower (P - P.comp (Polynomial.X - 1))
  refine ⟨r + 1, Nat.ceil (P.eval (r : ℚ)), ?_⟩
  intro I hP
  obtain ⟨v, hv, hregular⟩ := exists_regular_hyperplane_coefficients (n + 1) I
  obtain ⟨J, hJ, hcomp⟩ :=
    native_hyperplane_saturation_comparison_aux n I v hv hregular P hP
  have hrestr : ∀ i : ℕ, 0 < i → Subsingleton (GradedModule.H
      ((linearHyperplane (idealCechModule (n + 1) I.ideal) v).shift
        ((r : ℤ) - i)) i) := by
    intro i hi
    haveI := hr J hJ i hi
    exact (hcomp ((r : ℤ) - i) i).some.injective.subsingleton
  have hrest := native_regularity_successor_aux
    (linearHyperplane (idealCechModule (n + 1) I.ideal) v) r hrestr
  have hhigher := ideal_higher_vanishing_of_regular_hyperplane
    (n + 1) I.ideal (r + 1) v hv hregular hrest
  refine ⟨⟨v, hv, hregular, hrest⟩, hhigher, ?_⟩
  have heuler := native_ideal_euler_polynomial_aux (n + 1) I P hP r
  have hsum : (∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j *
      (Module.finrank ℂ (GradedModule.H
        ((idealCechModule (n + 1) I.ideal).shift (r : ℤ)) (j + 1)) : ℚ)) =
      (Module.finrank ℂ (GradedModule.H
        ((idealCechModule (n + 1) I.ideal).shift (r : ℤ)) 1) : ℚ) := by
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.zero_add]
    · intro j hj hj0
      haveI : Subsingleton (GradedModule.H
          ((idealCechModule (n + 1) I.ideal).shift (r : ℤ)) (j + 1)) := by
        have h := hhigher j (j + 1) (by omega)
        convert h using 1 <;> congr 2 <;> omega
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  rw [hsum] at heuler
  have hle : (Module.finrank ℂ (GradedModule.H
      ((idealCechModule (n + 1) I.ideal).shift (r : ℤ)) 1) : ℚ) ≤
      (Nat.ceil (P.eval (r : ℚ)) : ℚ) := by
    calc
      _ ≤ P.eval (r : ℚ) := by
        rw [heuler]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      _ ≤ _ := Nat.le_ceil _
  have hnat : Module.finrank ℂ (GradedModule.H
      ((idealCechModule (n + 1) I.ideal).shift (r : ℤ)) 1) ≤
      Nat.ceil (P.eval (r : ℚ)) := by exact_mod_cast hle
  have ht : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
  rw [ht]
  exact hnat

/-- Checked: the H¹ dimensions decrease, and equality propagates, once all higher
regularity rows vanish and the hyperplane restriction is b-regular.
The equation must be regular on the coordinate quotient S/I, so that the
ambient-carrier restriction computes I/lI. The restriction hypothesis is essential: higher-row vanishing alone need not
make the deficiency dimensions nonincreasing. The proof uses hyperplane H⁰ multiplication;
individual Serre vanishing then turns this into strict descent until zero.
Source: Nitsure §2, Remark 2.2 and proof of Theorem 2.3; Mumford, Lecture 14. -/
theorem hyperplane_H1_plateau_aux (n : ℕ) (I : SaturatedIdeal n) (b : ℕ)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (hregular : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal)
    (hrest : ∀ i : ℕ, 0 < i → Subsingleton (GradedModule.H
      ((linearHyperplane (idealCechModule n I.ideal) v).shift ((b : ℤ) - i)) i))
    (hhigher : ∀ k i : ℕ, 2 ≤ i → Subsingleton (GradedModule.H
      ((idealCechModule n I.ideal).shift (((b + k : ℕ) : ℤ) - i)) i)) :
    let f := fun k : ℕ => Module.finrank ℂ (GradedModule.H
      ((idealCechModule n I.ideal).shift (((b + k : ℕ) : ℤ) - 1)) 1)
    (∀ k, f (k + 1) ≤ f k) ∧
      (∀ k, f (k + 1) = f k → f (k + 1 + 1) = f (k + 1)) := by
  exact ⟨ideal_H1_dimension_nonincreasing n I.ideal b v hv hregular hrest,
    ideal_H1_plateau_propagates n I.ideal b v hv hregular hrest⟩

/-- Checked: numerical assembly of the dimension-induction estimates.
Open: saturation comparison and the Euler formula remain dependencies.
Source: Nitsure §2, proof of Theorem 2.3. -/
theorem uniform_regularity_induction (n : ℕ) (P : Polynomial ℚ)
    (hlower : ∀ Q : Polynomial ℚ, ∃ r : ℕ, ∀ J : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n J.ideal d : ℚ) = Q.eval (d : ℚ)) →
      ∀ i : ℕ, 0 < i → Subsingleton
        (GradedModule.H ((idealCechModule n J.ideal).shift ((r : ℤ) - i)) i)) :
    ∃ m : ℕ, ∀ I : SaturatedIdeal (n + 1),
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction (n + 1) I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ i : ℕ, 0 < i → Subsingleton
        (GradedModule.H ((idealCechModule (n + 1) I.ideal).shift ((m : ℤ) - i)) i) := by
  obtain ⟨b, c, hbc⟩ := uniform_hyperplane_estimate_aux n P hlower
  refine ⟨b + c, fun I hP i hi => ?_⟩
  obtain ⟨⟨v, hv, hregular, hrest⟩, hhigher, hbound⟩ := hbc I hP
  by_cases hi1 : i = 1
  · subst i
    let D := idealCechModule (n + 1) I.ideal
    let f := fun k : ℕ => Module.finrank ℂ
      (GradedModule.H (D.shift (((b + k : ℕ) : ℤ) - 1)) 1)
    obtain ⟨hmono, hplateau⟩ := hyperplane_H1_plateau_aux (n + 1) I b v hv hregular hrest hhigher
    obtain ⟨N, hN⟩ := ideal_cech_eventual_vanishing (n + 1) I.ideal
    have hevent : ∃ N : ℕ, ∀ k ≥ N, f k = 0 := by
      refine ⟨N + 1, fun k hk => ?_⟩
      haveI := hN (((b + k : ℕ) : ℤ) - 1) (by omega) 1 (by omega)
      exact Module.finrank_zero_of_subsingleton
    have hzero : f c = 0 := mumford_descent_bound f hmono hplateau hevent c (by
      simpa only [f, D, Nat.add_zero] using hbound)
    haveI : Module.Finite ℂ (GradedModule.H (D.shift (((b + c : ℕ) : ℤ) - 1)) 1) :=
      GradedModule.finite_cohomology_of_isFG _
        ⟨shiftGradedPresentation (idealCechPresentation (n + 1) I.ideal) _⟩ 1
    exact (Module.finrank_zero_iff.mp hzero)
  · exact hhigher c i (by omega)

#print axioms uniform_regularity_induction
#print axioms uniform_hyperplane_estimate_aux
#print axioms hyperplane_H1_plateau_aux
end HodgeLean.Foundations.Library.Hilbert
