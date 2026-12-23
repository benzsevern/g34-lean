module

public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import HodgeLean.Foundations.Library.Hilbert.RegularityGeometry
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-! # Graded algebra steps for the Grassmannian construction

Open: uniform generation. Checked: truncation recovery and injectivity.
The definitions retain actual polynomial ideals.
Checked: no substitute algebraicity or parameter-coverage proposition is introduced.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Open: the bounded-generation consequence of uniform Castelnuovo–Mumford regularity.
The bound depends on the polynomial and ambient dimension, not the individual ideal.
It also bounds the degree from which the Hilbert function equals the polynomial.
Source: Nitsure, Construction of Hilbert and Quot Schemes, Theorem 2.3, uniform regularity
for subschemes of projective space with fixed Hilbert polynomial. -/
theorem uniform_generation_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ m : ℕ, ∀ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ m, a.IsHomogeneous d} ∧
      ∀ d ≥ m, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨m, hm⟩ := uniform_native_regularity_aux n P
  refine ⟨m, fun I hP => ?_⟩
  have hreg := hm I.ideal I.homogeneous I.saturated hP
  exact ⟨native_regularity_generates_aux n I.ideal I.homogeneous I.saturated m hreg,
    native_regularity_postulation_aux n I.ideal I.homogeneous I.saturated m hreg P hP⟩

/-- Checked: a saturated homogeneous ideal is recovered from any sufficiently high truncation.
This is the injectivity step for assigning a subscheme its degree-m Grassmannian point.
Source: Nitsure, §§2–3 (regularity and multiplication of homogeneous equations). -/
theorem recover_from_truncation_aux (n : ℕ) (I : SaturatedIdeal n) (m : ℕ)
    (hgen : I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ m, a.IsHomogeneous d}) :
    (I.ideal : Set _) = {a | ∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ Ideal.span ((fun b : equationSpace n I.ideal m => b.1.1) '' Set.univ)} := by
  classical
  let J := Ideal.span ((fun b : equationSpace n I.ideal m => b.1.1) '' Set.univ)
  have hJI : J ≤ I.ideal := Ideal.span_le.2 (by
    rintro a ⟨b, _, rfl⟩
    exact b.2)
  ext a
  constructor
  · intro ha
    refine ⟨m, fun b => ?_⟩
    change b.1 * a ∈ J
    rw [hgen] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨haI, d, hd, had⟩ := ha
      have hb : b.1 ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d *
          homogeneousSubmodule (Fin (n + 1)) ℂ (m - d) := by
        rw [← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) d, ← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) (m - d),
          ← pow_add, Nat.add_sub_of_le hd, homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) m]
        exact b.2
      refine Submodule.mul_induction_on hb (fun r hr t ht => ?_) (fun r t hr ht => ?_)
      ·
        have hta : t * a ∈ J := by
          apply Ideal.subset_span
          refine ⟨⟨⟨t * a, ?_⟩, ?_⟩, Set.mem_univ _, rfl⟩
          · change (t * a).IsHomogeneous m
            have h := (ht : t.IsHomogeneous (m - d)).mul had
            simpa only [Nat.sub_add_cancel hd] using h
          · exact I.ideal.mul_mem_left t haI
        simpa only [mul_assoc] using J.mul_mem_left r hta
      · simpa only [add_mul] using J.add_mem hr ht
    | zero => simpa only [mul_zero] using J.zero_mem
    | add a c _ _ ha hc => simpa only [mul_add] using J.add_mem ha hc
    | smul r a _ ha =>
      change b.1 * (r * a) ∈ J
      simpa only [mul_left_comm b.1 r a] using J.mul_mem_left r ha
  · rintro ⟨d, hd⟩
    exact I.saturated a ⟨d, fun b => hJI (hd b)⟩

/-- Checked: the degree-m quotient kernel distinguishes bounded saturated ideals.
Source: Nitsure, §§2,5 (the injectivity of the Grassmannian assignment). -/
theorem ideal_eq_of_equationSpace_eq (n m : ℕ) (I J : SaturatedIdeal n)
    (hI : I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ m, a.IsHomogeneous d})
    (hJ : J.ideal = Ideal.span {a | a ∈ J.ideal ∧ ∃ d ≤ m, a.IsHomogeneous d})
    (heq : equationSpace n I.ideal m = equationSpace n J.ideal m) :
    I.ideal = J.ideal := by
  have hsets : (fun b : equationSpace n I.ideal m => b.1.1) '' Set.univ =
      (fun b : equationSpace n J.ideal m => b.1.1) '' Set.univ := by
    ext a
    constructor
    · rintro ⟨b, _, rfl⟩
      exact ⟨⟨b.1, heq ▸ b.2⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨b, _, rfl⟩
      exact ⟨⟨b.1, heq.symm ▸ b.2⟩, Set.mem_univ _, rfl⟩
  apply SetLike.coe_injective
  rw [recover_from_truncation_aux n I m hI, recover_from_truncation_aux n J m hJ, hsets]

/-- Checked: the degree-m space consists exactly of the degree-m equations in the ideal.
Source: the definition of equationSpace. -/
theorem mem_equationSpace (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (d : ℕ) (a : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    a ∈ equationSpace n I d ↔ a.1 ∈ I := Iff.rfl

#print axioms degree_quotient_finite
#print axioms uniform_generation_aux
#print axioms recover_from_truncation_aux
#print axioms ideal_eq_of_equationSpace_eq
#print axioms mem_equationSpace

end HodgeLean.Foundations.Library.Hilbert
