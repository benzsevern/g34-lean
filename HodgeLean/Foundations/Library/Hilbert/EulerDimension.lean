module

public import HodgeLean.Foundations.Library.Hilbert.EulerPoint
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneComparison
public import HodgeLean.Foundations.Library.Hilbert.IdealHyperplaneSequence
public import HodgeLean.Foundations.Library.Hilbert.RegularHyperplaneChoice

@[expose] public section

/-! # Euler differences across a regular hyperplane

Cohomology comparisons respect Euler characteristics despite the
change in cover length.
-/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a comparison with a complex on a cover one dimension smaller
identifies Euler characteristics; its extra top group vanishes.
Source: Hartshorne III.4, invariance of Euler characteristic under cohomology isomorphisms. -/
theorem nativeEuler_eq_of_dimension_comparison {n : ℕ}
    (D : GradedModule ℂ (n + 1)) (E : GradedModule ℂ n)
    (h : ∀ i, Nonempty (GradedModule.H D i ≃ₗ[ℂ] GradedModule.H E i)) :
    nativeCechEuler D = nativeCechEuler E := by
  unfold nativeCechEuler
  simp_rw [← (h _).some.finrank_eq]
  rw [Finset.sum_range_succ]
  haveI : Subsingleton (GradedModule.H E (n + 1)) :=
    GradedModule.subsingleton_cohomology_of_lt E (by omega)
  haveI : Subsingleton (GradedModule.H D (n + 1)) :=
    (h (n + 1)).some.injective.subsingleton
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero]

/-- The actual unit ideal, with its homogeneous and saturation proofs. -/
def unitSaturatedIdeal (n : ℕ) : SaturatedIdeal n where
  ideal := ⊤
  homogeneous := Ideal.IsHomogeneous.top _
  saturated _ _ := Submodule.mem_top

/-- Checked: the regular-hyperplane Euler difference for an ideal, with the
geometric comparison supplied explicitly.
Source: Nitsure §2, hyperplane exact sequence; Hartshorne III.4, Euler additivity. -/
theorem ideal_nativeEuler_difference {n : ℕ} (I : SaturatedIdeal (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (hv : v ≠ 0)
    (hreg : ∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal)
    (J : SaturatedIdeal n)
    (hcomp : ∀ t i, Nonempty
      (GradedModule.H ((linearHyperplane (idealCechModule (n + 1) I.ideal) v).shift t) i
        ≃ₗ[ℂ] GradedModule.H ((idealCechModule n J.ideal).shift t) i)) (d : ℕ) :
    nativeCechEuler ((idealCechModule (n + 1) I.ideal).shift ((d + 1 : ℕ) : ℤ)) -
        nativeCechEuler ((idealCechModule (n + 1) I.ideal).shift (d : ℤ)) =
      nativeCechEuler ((idealCechModule n J.ideal).shift ((d + 1 : ℕ) : ℤ)) := by
  have h := native_hyperplane_euler_difference (idealCechModule (n + 1) I.ideal)
    ⟨idealCechPresentation (n + 1) I.ideal⟩ v
    (ideal_linearEquation_injective (n + 1) I.ideal v hv)
    (ideal_linearEquation_strict (n + 1) I.ideal v hv hreg) (d : ℤ)
  rw [← Nat.cast_add_one] at h
  rw [h]
  exact nativeEuler_eq_of_dimension_comparison _ _ (hcomp _)

/-- Checked: the free complex has the lower-dimensional free Euler difference.
Source: Hartshorne III.4–5, the hyperplane sequence for the structure sheaf. -/
theorem free_nativeEuler_difference (n : ℕ) (v : Fin (n + 1 + 1) → ℂ)
    (hv : v ≠ 0) (d : ℕ) :
    nativeCechEuler ((GradedModule.free ℂ (n + 1)).shift ((d + 1 : ℕ) : ℤ)) -
        nativeCechEuler ((GradedModule.free ℂ (n + 1)).shift (d : ℤ)) =
      nativeCechEuler ((GradedModule.free ℂ n).shift ((d + 1 : ℕ) : ℤ)) := by
  let U := unitSaturatedIdeal (n + 1)
  have hreg : ∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ U.ideal → a ∈ U.ideal := fun _ _ => Submodule.mem_top
  have hP : ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction (n + 1) U.ideal d : ℚ) = (0 : Polynomial ℚ).eval (d : ℚ) := by
    refine ⟨0, fun d _ => ?_⟩
    rw [show U.ideal = ⊤ from rfl, quotientHilbertFunction_top, Nat.cast_zero,
      Polynomial.eval_zero]
  obtain ⟨J, hJ, hcomp⟩ :=
    native_hyperplane_saturation_comparison_aux n U v hv hreg 0 hP
  have htop : J.ideal = ⊤ := by
    apply saturated_eq_top_of_eventual_zero n J.ideal J.saturated
    obtain ⟨b, hb⟩ := hJ
    refine ⟨b, fun d hd => ?_⟩
    change (quotientHilbertFunction n J.ideal d : ℚ) = 0
    simpa only [Polynomial.zero_comp, sub_self, Polynomial.eval_zero] using hb d hd
  have h := ideal_nativeEuler_difference U v hv hreg J hcomp d
  simpa only [U, unitSaturatedIdeal, htop, idealCechModule_top] using h

#print axioms free_nativeEuler_difference
#print axioms nativeEuler_eq_of_dimension_comparison
#print axioms unitSaturatedIdeal
#print axioms ideal_nativeEuler_difference
end HodgeLean.Foundations.Library.Hilbert
