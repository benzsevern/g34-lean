module

public import HodgeLean.Foundations.Library.Hilbert.HyperplaneSections
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-! # Choosing a regular hyperpsaturation rules out associated primes containing all linear equations.
The infinitude of the ground field then gives a linear non-zero-divisor.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a saturated homogeneous ideal has a linear non-zero-divisor on its
coordinate quotient. Saturation excludes the irrelevant associated prime, and a finite
union of proper linear subspaces cannot cover the linear equations over ℂ.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §2, choice of a hyperplane
avoiding associated points; Mumford, Lectures on Curves on an Algebraic Surface, Lecture 14. -/
theorem exists_regular_linearForm (n : ℕ) (I : SaturatedIdeal n) :
    ∃ l : homogeneousSubmodule (Fin (n + 1)) ℂ 1,
      ∀ a, a * l.1 ∈ I.ideal → a ∈ I.ideal := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let Q := R ⧸ I.ideal
  let A := associatedPrimes R Q
  haveI : Finite A := (associatedPrimes.finite R Q).to_subtype
  let W : A → Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ 1) :=
    fun p => (p.1.restrictScalars ℂ).comap
      (homogeneousSubmodule (Fin (n + 1)) ℂ 1).subtype
  have hproper : ∀ p, W p ≠ ⊤ := by
    intro p htop
    obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp p.2
    have hx0 : x ≠ 0 := by
      intro hz
      apply hp.ne_top
      rw [hx, hz]
      ext r
      simp only [Submodule.mem_colon_singleton, smul_zero, Submodule.zero_mem,
        Submodule.mem_top]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ I.ideal := I.saturated a ⟨1, fun b => by
      have hb : b.1 ∈ p.1 := by
        have hb' : b ∈ W p := htop ▸ Submodule.mem_top
        exact hb'
      rw [hx] at hb
      have hba := (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp hb)
      change Ideal.Quotient.mk I.ideal (b.1 * a) = 0 at hba
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hba⟩
    exact hx0 ((Ideal.Quotient.eq_zero_iff_mem).mpr ha)
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hproper
  refine ⟨l, fun a ha => ?_⟩
  by_contra hna
  have hz : l.1 ∈ ⋃ p ∈ associatedPrimes R Q, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors R Q]
    refine ⟨Ideal.Quotient.mk I.ideal a, ?_, ?_⟩
    · exact fun h => hna (Ideal.Quotient.eq_zero_iff_mem.mp h)
    · change Ideal.Quotient.mk I.ideal (l.1 * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [mul_comm] using ha)
  obtain ⟨p, hp, hlp⟩ := Set.mem_iUnion₂.mp hz
  exact hl ⟨p, hp⟩ hlp

/-- Checked: for a proper saturated homogeneous ideal the chosen regular linear
equation is nonzero, so it defines an actual projective hyperplane.
Source: Nitsure, §2, hyperplanes avoiding the associated points of O/I. -/
theorem exists_regular_nonzero_linearForm (n : ℕ) (I : SaturatedIdeal n)
    (hproper : I.ideal ≠ ⊤) :
    ∃ l : homogeneousSubmodule (Fin (n + 1)) ℂ 1, l.1 ≠ 0 ∧
      ∀ a, a * l.1 ∈ I.ideal → a ∈ I.ideal := by
  obtain ⟨l, hl⟩ := exists_regular_linearForm n I
  refine ⟨l, ?_, hl⟩
  intro hz
  apply hproper
  apply (Ideal.eq_top_iff_one _).mpr
  apply hl 1
  rw [hz, mul_zero]
  exact I.ideal.zero_mem

#print axioms exists_regular_nonzero_linearForm

#print axioms exists_regular_linearForm

end HodgeLean.Foundations.Library.Hilbert
