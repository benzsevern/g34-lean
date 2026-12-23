module

public import HodgeLean.Foundations.Library.Hilbert.EquationGeneration

@[expose] public section

/-! # Multiplication of bounded equation spaces

This is a graded-algebra consequence of a generation bound. It does not assert that
the bound is uniform in the Hilbert polynomial.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: above a homogeneous generation bound, every equation is a sum of
products of degree-(d-m) forms and degree-m equations. This retains actual polynomial
subspaces, and supplies the multiplication relations for the Grassmannian construction.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §§2,5, homogeneous
multiplication after a generation bound; this statement is its graded-algebra part. -/
theorem bounded_equations_mul (n m d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (hmd : m ≤ d)
    (hgen : I = Ideal.span {a | a ∈ I ∧ ∃ k ≤ m, a.IsHomogeneous k}) :
    I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ d =
      homogeneousSubmodule (Fin (n + 1)) ℂ (d - m) *
        (I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ m) := by
  classical
  let H := homogeneousSubmodule (Fin (n + 1)) ℂ
  let K := H (d - m) * (I.restrictScalars ℂ ⊓ H m)
  have hproj : ∀ a ∈ I, ∀ r, (DirectSum.decompose H (r * a) d : MvPolynomial (Fin (n + 1)) ℂ) ∈ K := by
    intro a ha
    rw [hgen] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨haI, k, hkm, hak⟩ := ha
      intro r
      rw [DirectSum.coe_decompose_mul_of_right_mem_of_le H hak (hkm.trans hmd)]
      have heq : H (d - k) = H (d - m) * H (m - k) := by
        dsimp only [H]
        rw [← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) (d - k),
          ← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) (d - m),
          ← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) (m - k), ← pow_add]
        congr 1
        omega
      have hr : (DirectSum.decompose H r (d - k) : MvPolynomial (Fin (n + 1)) ℂ) ∈
          H (d - m) * H (m - k) := heq ▸ (DirectSum.decompose H r (d - k)).2
      refine Submodule.mul_induction_on hr (fun s hs t ht => ?_) (fun s t hs ht => ?_)
      · have hta : t * a ∈ I.restrictScalars ℂ ⊓ H m := by
          refine ⟨I.mul_mem_left t haI, ?_⟩
          change (t * a).IsHomogeneous m
          have hh := (ht : t.IsHomogeneous (m - k)).mul hak
          simpa only [Nat.sub_add_cancel hkm] using hh
        simpa only [mul_assoc] using Submodule.mul_mem_mul hs hta
      · simpa only [add_mul] using K.add_mem hs ht
    | zero =>
      intro r
      rw [mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
      exact K.zero_mem
    | add a b _ _ ha hb =>
      intro r
      rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact K.add_mem (ha r) (hb r)
    | smul c a _ ha =>
      intro r
      change (DirectSum.decompose H (r * (c * a)) d : MvPolynomial (Fin (n + 1)) ℂ) ∈ K
      rw [← mul_assoc]
      exact ha (r * c)
  apply le_antisymm
  · intro a ha
    have h := hproj a ha.1 1
    rw [one_mul, DirectSum.decompose_of_mem_same H ha.2] at h
    exact h
  · intro a ha
    refine Submodule.mul_induction_on ha (fun r hr t ht => ?_) (fun r t hr ht => ?_)
    · refine ⟨I.mul_mem_left r ht.1, ?_⟩
      change (r * t).IsHomogeneous d
      have h := (hr : r.IsHomogeneous (d - m)).mul ht.2
      simpa only [Nat.sub_add_cancel hmd] using h
    · exact ⟨I.add_mem hr.1 ht.1, (H d).add_mem hr.2 ht.2⟩

#print axioms bounded_equations_mul

end HodgeLean.Foundations.Library.Hilbert
