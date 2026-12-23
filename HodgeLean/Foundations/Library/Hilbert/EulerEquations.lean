module

public import HodgeLean.Foundations.Library.Hilbert.CechEuler
public import HodgeLean.Foundations.Library.Hilbert.CechVanishing
public import HodgeLean.Foundations.Library.Hilbert.GlobalEquations
public import HodgeLean.Foundations.Library.Hilbert.RegularityBase

@[expose] public section

/-! # Equation ranks and the native Euler correction

Checked: the equation/global-section comparison gives the degree-zero term of
Euler's formula in positive ambient dimension. The zero-dimensional formula
and the eventual-degree formula hold without a hyperplane comparison.
-/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Homogeneous equations with their two equivalent subtype presentations. -/
def equationGradeEquiv (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    equationSpace n I d ≃ₗ[ℂ] (idealCechModule n I).grade (d : ℤ) where
  toFun a := ⟨a.1.1, by
    rw [idealCechModule_grade]
    exact ⟨a.2, a.1.2⟩⟩
  invFun a := ⟨⟨a.1, by
    have h := a.2
    simp only [idealCechModule_grade] at h
    exact h.2⟩, by
    have h := a.2
    simp only [idealCechModule_grade] at h
    exact h.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Checked: the coordinate quotient rank and native H⁰ rank add to the
rank of all homogeneous forms, for a saturated ideal in positive dimension.
Source: Hartshorne II.5, saturated equations and global sections. -/
theorem saturated_hilbertFunction_add_global_rank (n d : ℕ)
    (I : SaturatedIdeal n) (hn : 1 ≤ n) :
    quotientHilbertFunction n I.ideal d +
      Module.finrank ℂ (GradedModule.H ((idealCechModule n I.ideal).shift (d : ℤ)) 0) =
        Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) := by
  haveI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) d)
  have e := (equationGradeEquiv n d I.ideal).trans
    (saturated_gradeGlobalEquiv n I.ideal I.saturated (d : ℤ) hn)
  rw [← e.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (equationSpace n I.ideal d)

/-- Checked: expanding native Euler separates its global-section rank from
all the positive-degree correction terms, with the signs used by postulation.
Source: Hartshorne III.4, Euler characteristic of a bounded complex. -/
theorem nativeCechEuler_expand {n : ℕ} (D : GradedModule ℂ n) :
    nativeCechEuler D = (Module.finrank ℂ (GradedModule.H D 0) : ℚ) -
      ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
        (Module.finrank ℂ (GradedModule.H D (j + 1)) : ℚ) := by
  unfold nativeCechEuler
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- Checked: the native Euler defect equals the coordinate Hilbert function
plus the actual positive-cohomology correction, in every natural degree.
Source: Hartshorne II.5 and III.5, equations and Euler characteristic. -/
theorem native_euler_defect_eq_hilbert_correction (n d : ℕ)
    (I : SaturatedIdeal n) (hn : 1 ≤ n) :
    (Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) : ℚ) -
        nativeCechEuler ((idealCechModule n I.ideal).shift (d : ℤ)) =
      (quotientHilbertFunction n I.ideal d : ℚ) +
        ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
          (Module.finrank ℂ (GradedModule.H
            ((idealCechModule n I.ideal).shift (d : ℤ)) (j + 1)) : ℚ) := by
  have h := saturated_hilbertFunction_add_global_rank n d I hn
  have hq : (quotientHilbertFunction n I.ideal d : ℚ) +
      (Module.finrank ℂ (GradedModule.H
        ((idealCechModule n I.ideal).shift (d : ℤ)) 0) : ℚ) =
      (Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) : ℚ) := by
    exact_mod_cast h
  rw [nativeCechEuler_expand]
  linarith

/-- Checked: Euler's postulation formula in ambient dimension zero.
Source: Nitsure §2, the projective-point base case. -/
theorem native_ideal_euler_polynomial_zero (I : SaturatedIdeal 0)
    (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction 0 I.ideal d : ℚ) = P.eval (d : ℚ)) (d : ℕ) :
    P.eval (d : ℚ) = (quotientHilbertFunction 0 I.ideal d : ℚ) +
      ∑ j ∈ Finset.range 0, (-1 : ℚ) ^ j *
        (Module.finrank ℂ (GradedModule.H
          ((idealCechModule 0 I.ideal).shift (d : ℤ)) (j + 1)) : ℚ) := by
  rw [Finset.sum_range_zero, add_zero]
  exact ((uniform_generation_zero P I hP).2 d).symm

/-- Checked: an ideal's native positive-cohomology Euler correction eventually
vanishes. This uses only individual Serre vanishing, with no uniform bound.
Source: Hartshorne III.5, Serre vanishing. -/
theorem ideal_euler_correction_eventually_zero (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∃ b : ℕ, ∀ d ≥ b,
      (∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
        (Module.finrank ℂ (GradedModule.H
          ((idealCechModule n I).shift (d : ℤ)) (j + 1)) : ℚ)) = 0 := by
  obtain ⟨b, hb⟩ := ideal_cech_eventual_vanishing n I
  refine ⟨b, fun d hd => Finset.sum_eq_zero fun j _ => ?_⟩
  haveI := hb (d : ℤ) (by exact_mod_cast hd) (j + 1) (by omega)
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- Checked: the postulation formula holds in all sufficiently large degrees
before any dimension-induction argument.
Source: Hartshorne III.5, eventual Hilbert polynomial and Serre vanishing. -/
theorem native_ideal_euler_polynomial_eventually (n : ℕ) (I : SaturatedIdeal n)
    (P : Polynomial ℚ)
    (hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∃ b : ℕ, ∀ d ≥ b,
      P.eval (d : ℚ) = (quotientHilbertFunction n I.ideal d : ℚ) +
        ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
          (Module.finrank ℂ (GradedModule.H
            ((idealCechModule n I.ideal).shift (d : ℤ)) (j + 1)) : ℚ) := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := ideal_euler_correction_eventually_zero n I.ideal
  refine ⟨max a b, fun d hd => ?_⟩
  rw [hb d (by omega), add_zero, ha d (by omega)]

#print axioms equationGradeEquiv
#print axioms saturated_hilbertFunction_add_global_rank
#print axioms nativeCechEuler_expand
#print axioms native_euler_defect_eq_hilbert_correction
#print axioms native_ideal_euler_polynomial_zero
#print axioms ideal_euler_correction_eventually_zero
#print axioms native_ideal_euler_polynomial_eventually
end HodgeLean.Foundations.Library.Hilbert
