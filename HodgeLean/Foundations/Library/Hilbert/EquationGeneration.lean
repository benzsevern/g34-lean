module

public import HodgeLean.Foundations.Library.Hilbert.GlobalEquations
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

@[expose] public section

/-! # From successive multiplication to bounded generation

This module supplies the algebraic assembly after the multiplication theorem.
-/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a homogeneous ideal in finitely many variables has a finite homogeneous
set of generators, retaining the degrees of those generators.
Source: Hilbert's basis theorem; Nitsure, Construction of Hilbert and Quot Schemes,
§2 (homogeneous ideals in a polynomial ring). -/
theorem finite_homogeneous_generators (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ F : Finset (MvPolynomial (Fin (n + 1)) ℂ),
      I = Ideal.span (F : Set _) ∧
      ∀ a ∈ F, a ∈ I ∧ ∃ d : ℕ, a.IsHomogeneous d := by
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (homogeneousSubmodule (Fin (n + 1)) ℂ) I).mp hI
  have hfg : (Ideal.span ((fun b : SetLike.homogeneousSubmonoid
      (homogeneousSubmodule (Fin (n + 1)) ℂ) => b.1) '' S)).FG := by
    rw [← hS]
    exact I.fg_of_isNoetherianRing
  obtain ⟨F, hF, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp hfg
  refine ⟨F, hS.trans hspan, fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hF ha
  exact ⟨hS ▸ Ideal.subset_span ⟨b, hb, rfl⟩, b.2⟩

/-- Checked: each homogeneous ideal has a finite degree bound for its generators.
This bound is allowed to depend on the ideal; uniformity is a separate statement.
Source: Hilbert's basis theorem; Nitsure, §2, homogeneous finite generation. -/
theorem individual_generation_bound (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ m : ℕ, I = Ideal.span {a | a ∈ I ∧ ∃ d ≤ m, a.IsHomogeneous d} := by
  classical
  obtain ⟨F, hspan, hF⟩ := finite_homogeneous_generators n I hI
  let d : F → ℕ := fun a => (hF a a.2).2.choose
  refine ⟨Finset.univ.sup d, le_antisymm ?_ (Ideal.span_le.2 fun a ha => ha.1)⟩
  apply le_trans hspan.le
  apply Ideal.span_mono
  intro a ha
  exact ⟨(hF a ha).1, d ⟨a, ha⟩, Finset.le_sup (Finset.mem_univ _),
    (hF a ha).2.choose_spec⟩

/-- Checked: surjective successive multiplication above degree m gives generation
in degrees at most m, as an equality of actual polynomial ideals. No cohomological
multiplication assertion is assumed to follow merely from finite generation.
Source: Nitsure, Construction of Hilbert and Quot Schemes, Lemma 2.1(a),
the homogeneous-ideal consequence of successive multiplication. -/
theorem generation_of_successive_equation_mul (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) (m : ℕ)
    (hmul : ∀ d ≥ m,
      I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) ≤
        homogeneousSubmodule (Fin (n + 1)) ℂ 1 *
          (I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ d)) :
    I = Ideal.span {a | a ∈ I ∧ ∃ d ≤ m, a.IsHomogeneous d} := by
  let H := homogeneousSubmodule (Fin (n + 1)) ℂ
  let J := Ideal.span {a | a ∈ I ∧ ∃ d ≤ m, a.IsHomogeneous d}
  have hdegree : ∀ d, ∀ a, a ∈ I.restrictScalars ℂ ⊓ H d → a ∈ J := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a ha
      by_cases hdm : d ≤ m
      · exact Ideal.subset_span ⟨ha.1, d, hdm, ha.2⟩
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        have he : m ≤ e := by omega
        have h := hmul e he ha
        refine Submodule.mul_induction_on h (fun r hr b hb => ?_) (fun r b hr hb => ?_)
        · exact J.mul_mem_left r (ih e (Nat.lt_succ_self e) b hb)
        · exact J.add_mem hr hb
  have hsubset : {a | a ∈ I ∧ ∃ d ≤ m, a.IsHomogeneous d} ⊆ (I : Set _) :=
    fun _ ha => ha.1
  apply le_antisymm ?_ (Ideal.span_le.mpr hsubset)
  change I ≤ J
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (homogeneousSubmodule (Fin (n + 1)) ℂ) I).mp hhom
  rw [hS]
  apply Ideal.span_le.mpr
  rintro a ⟨b, hb, rfl⟩
  obtain ⟨d, hd⟩ := b.2
  apply hdegree d b.1
  exact ⟨hS ▸ Ideal.subset_span ⟨b, hb, rfl⟩, hd⟩

#print axioms finite_homogeneous_generators
#print axioms individual_generation_bound
#print axioms generation_of_successive_equation_mul

end HodgeLean.Foundations.Library.Hilbert
