module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

/-! # Coefficient spans of extended polynomial ideals -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Extending a polynomial ideal is already its coefficient-linear span.
Source: Ideal.map and MvPolynomial.induction_on. -/
theorem polynomial_ideal_map_span
    {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal (MvPolynomial σ R)) :
    Submodule.span A (map (algebraMap R A) '' (I : Set (MvPolynomial σ R))) =
      (I.map (map (algebraMap R A))).restrictScalars A := by
  let W := Submodule.span A (map (algebraMap R A) '' (I : Set (MvPolynomial σ R)))
  have hX (i : σ) : ∀ q ∈ W, X i * q ∈ W := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨p, hp, rfl⟩ := hq
      apply Submodule.subset_span
      refine ⟨X i * p, I.mul_mem_left _ hp, ?_⟩
      rw [map_mul, map_X]
    | zero => simpa only [mul_zero] using W.zero_mem
    | add q r _ _ hq hr => simpa only [mul_add] using W.add_mem hq hr
    | smul a q _ hq => simpa only [mul_smul_comm] using W.smul_mem a hq
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact Ideal.mem_map_of_mem _ hp
  · intro p hp
    change p ∈ Ideal.span (map (algebraMap R A) '' (I : Set (MvPolynomial σ R))) at hp
    induction hp using Submodule.span_induction with
    | mem q hq => exact Submodule.subset_span hq
    | zero => exact W.zero_mem
    | add q r _ _ hq hr => exact W.add_mem hq hr
    | smul a q _ hq =>
      change a * q ∈ W
      induction a using MvPolynomial.induction_on with
      | C a => simpa only [MvPolynomial.smul_eq_C_mul] using W.smul_mem a hq
      | add a b ha hb => simpa only [add_mul] using W.add_mem ha hb
      | mul_X a i ha =>
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hX i (a * q) ha

#print axioms polynomial_ideal_map_span
end HodgeLean.Foundations.Library.Hilbert
