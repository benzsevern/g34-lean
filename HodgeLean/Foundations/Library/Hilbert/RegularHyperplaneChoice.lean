module

public import HodgeLean.Foundations.Library.Hilbert.GenericHyperplane

@[expose] public section

/-! # Coefficients of a general regular hyperplane -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the generic-hyperplane theorem supplies the coefficient vector
required by the native ideal complex, including the unit ideal.
Source: Nitsure §2, proof of Theorem 2.3, choice avoiding associated points. -/
theorem exists_regular_hyperplane_coefficients (n : ℕ) (I : SaturatedIdeal n) :
    ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧
      ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
        a * (∑ j, v j • X j) ∈ I.ideal → a ∈ I.ideal := by
  classical
  by_cases htop : I.ideal = ⊤
  · refine ⟨Pi.single 0 1, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simpa only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using this
    · intro a _
      rw [htop]
      exact Submodule.mem_top
  · obtain ⟨l, hl0, hreg⟩ := exists_regular_nonzero_linearForm n I htop
    have hl : l.1 ∈ Submodule.span ℂ (Set.range (X : Fin (n + 1) →
        MvPolynomial (Fin (n + 1)) ℂ)) := by
      rw [← homogeneousSubmodule_one_eq_span_X]
      exact l.2
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hl
    refine ⟨v, ?_, ?_⟩
    · intro hz
      apply hl0
      rw [← hv, hz]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    · intro a ha
      apply hreg a
      rw [← hv]
      exact ha

#print axioms exists_regular_hyperplane_coefficients
end HodgeLean.Foundations.Library.Hilbert
