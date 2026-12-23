module

public import HodgeLean.Foundations.Library.Hilbert.PolynomialIdealSpan
public import HodgeLean.Foundations.Library.Hilbert.QuotientBaseChange

@[expose] public section

/-! # Homogeneous ideal quotients under arbitrary coefficient extension -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree piece of an extended homogeneous ideal is the coefficient span
of its original degree piece, for an arbitrary coefficient algebra.
Source: polynomial_ideal_map_span and homogeneousComponent_mem_of_mem. -/
theorem homogeneous_ideal_baseChange_span
    {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] (d : ℕ)
    (I : Ideal (MvPolynomial σ R))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) :
    Submodule.span A
      (homogeneousCoefficientMap (σ := σ) (R := R) (A := A) d ''
        (((I.restrictScalars R).comap (homogeneousSubmodule σ R d).subtype) :
          Set (homogeneousSubmodule σ R d))) =
      ((Ideal.map (map (algebraMap R A)) I).restrictScalars A).comap
        (homogeneousSubmodule σ A d).subtype := by
  let W := Submodule.span A
      (homogeneousCoefficientMap (σ := σ) (R := R) (A := A) d ''
        (((I.restrictScalars R).comap (homogeneousSubmodule σ R d).subtype) :
          Set (homogeneousSubmodule σ R d)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact Ideal.mem_map_of_mem _ hp
  · intro p hp
    have hs : p.val ∈ Submodule.span A
        (map (algebraMap R A) '' (I : Set (MvPolynomial σ R))) := by
      rw [polynomial_ideal_map_span]
      exact hp
    have hproj : ∀ q ∈ Submodule.span A
        (map (algebraMap R A) '' (I : Set (MvPolynomial σ R))),
        homogeneousProjection (R := A) d q ∈ W := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨q, hq, rfl⟩ := hq
        apply Submodule.subset_span
        refine ⟨⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩,
          homogeneousComponent_mem_of_mem hI hq d, ?_⟩
        apply Subtype.ext
        exact (coefficient_map_homogeneousComponent (algebraMap R A) q d).symm
      | zero => simpa only [map_zero] using W.zero_mem
      | add q r _ _ hq hr => simpa only [map_add] using W.add_mem hq hr
      | smul a q _ hq => simpa only [map_smul] using W.smul_mem a hq
    have he : homogeneousProjection (R := A) d p.val = p :=
      Subtype.ext (homogeneousComponent_eq_self p.property)
    exact he ▸ hproj p.val hs

/-- Every coefficient extension commutes with the homogeneous quotient.
Source: quotient_baseChange_comparison and homogeneous_ideal_baseChange_span. -/
theorem homogeneous_quotient_baseChange_comparison
    {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] (d : ℕ)
    (I : Ideal (MvPolynomial σ R))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) :
    Nonempty (TensorProduct R A
      ((homogeneousSubmodule σ R d) ⧸
        (I.restrictScalars R).comap (homogeneousSubmodule σ R d).subtype) ≃ₗ[A]
      ((homogeneousSubmodule σ A d) ⧸
        ((Ideal.map (map (algebraMap R A)) I).restrictScalars A).comap
          (homogeneousSubmodule σ A d).subtype)) := by
  obtain ⟨e⟩ := quotient_baseChange_comparison
    (homogeneousCoefficientMap (σ := σ) (R := R) (A := A) d)
    (homogeneousCoefficientMap_isBaseChange d)
    ((I.restrictScalars R).comap (homogeneousSubmodule σ R d).subtype)
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ (homogeneous_ideal_baseChange_span d I hI))⟩

#print axioms homogeneous_ideal_baseChange_span
#print axioms homogeneous_quotient_baseChange_comparison
end HodgeLean.Foundations.Library.Hilbert
