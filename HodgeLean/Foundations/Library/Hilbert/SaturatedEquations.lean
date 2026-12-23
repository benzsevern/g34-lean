module

public import HodgeLean.Foundations.Library.Hilbert.IdealCech
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Nonzero coordinate quotients for proper saturated ideals -/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a saturated ideal with a zero homogeneous coordinate quotient in any
natural degree is the unit ideal. Saturation is used on the element one.
Source: saturation of homogeneous ideals; Hartshorne, Algebraic Geometry, II.5;
Nitsure, §2, the empty subscheme case. -/
theorem saturated_eq_top_of_degree_quotient_zero (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (d : ℕ)
    (hzero : Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
      (I.restrictScalars ℂ).comap
        (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) = 0) : I = ⊤ := by
  haveI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) d)
  let K := (I.restrictScalars ℂ).comap
    (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype
  have hsub : Subsingleton ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸ K) :=
    Module.finrank_zero_iff.mp hzero
  apply (Ideal.eq_top_iff_one _).mpr
  apply hsat 1
  refine ⟨d, fun b => ?_⟩
  have hb : Submodule.Quotient.mk b = (0 : (homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸ K) :=
    hsub.elim _ _
  have hmem : b.1 ∈ I := (Submodule.Quotient.mk_eq_zero K).mp hb
  simpa only [mul_one] using hmem

/-- Checked: the native ideal complex of the unit ideal is the free polynomial
complex. Its grades and coordinate operators agree, not only its cohomology dimensions.
Source: the definition of idealCechModule. -/
theorem idealCechModule_top (n : ℕ) :
    idealCechModule n ⊤ = GradedModule.free ℂ n := by
  simp only [idealCechModule, GradedModule.sub, GradedModule.free, Submodule.restrictScalars_top]
  congr 1
  funext d
  exact inf_top_eq (GradedModule.freeGrade ℂ n d)

/-- Checked: a saturated ideal whose coordinate Hilbert function is eventually
zero defines the empty projective subscheme, and is the unit ideal.
Source: saturation of homogeneous ideals; Nitsure, §2, the zero Hilbert polynomial. -/
theorem saturated_eq_top_of_eventual_zero (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I)
    (hzero : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
        (I.restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) : ℚ) = 0) : I = ⊤ := by
  obtain ⟨d₀, hd₀⟩ := hzero
  apply saturated_eq_top_of_degree_quotient_zero n I hsat d₀
  exact Nat.cast_eq_zero.mp (hd₀ d₀ (le_refl d₀))

#print axioms saturated_eq_top_of_eventual_zero

#print axioms saturated_eq_top_of_degree_quotient_zero
#print axioms idealCechModule_top

end HodgeLean.Foundations.Library.Hilbert
