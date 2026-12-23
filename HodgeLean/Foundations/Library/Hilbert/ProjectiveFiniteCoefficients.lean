module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFiniteCoefficientsProofs

/-! # Finite-coefficient projective models

Implication from a characteristic-zero closed projective subscheme to a
finite-coefficient model with a complex realization. The twist comparison uses
the coefficient morphism on actual projective spaces. Cohomological field
transfer is a separate step.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Descend the defining ideal sheaf to a finitely generated rational subfield.
Source: Stacks Project, Lemma 27.13.7 (03GL), checked against source, and the Hilbert basis theorem. -/
theorem projectiveIdeal_exists_fg_model (K : Type) [Field K] [CharZero K]
    (n : ℕ) (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData) :
    ∃ k : IntermediateField ℚ K, k.FG ∧
      ∃ J₀ : (Proj (homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData,
        J₀.comap (ProjSpace.map k K n) = J :=
  ProjectiveFiniteCoefficientsProofs.projectiveIdeal_exists_fg_model_aux K n J


#print axioms projectiveIdeal_exists_fg_model

/-- Embed a finitely generated rational field using a transcendence basis.
Source: Mathlib, `exists_finset_isTranscendenceBasis` and `IsAlgClosed.lift` (checked against source). -/
theorem fgIntermediateField_embeds_complex (K : Type) [Field K] [CharZero K]
    (k : IntermediateField ℚ K) (hk : k.FG) :
    Nonempty (k →+* ℂ) :=
  ProjectiveFiniteCoefficientsProofs.fgIntermediateField_embeds_complex_aux K k hk


#print axioms fgIntermediateField_embeds_complex

/-- Identify the pullback of the degree twist along the projective coefficient map, for any
commutative coefficient algebra `R → A` (for example a commutative `ℂ`-algebra `A`).
The field statement `projectiveTwist_coefficientExtension` below is the special case.
Source: Stacks Project (2026), Tag 01XS, §30.8, as for the field case (checked against source). -/
theorem projectiveTwist_coefficientExtension_commRing (R A : Type) [CommRing R] [CommRing A]
    [Algebra R A] (n d : ℕ) :
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map R A n)).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d) ≅ (ProjSpace.twistingSheaf A n).tensorPow d) :=
  ProjectiveFiniteCoefficientsProofs.projectiveTwist_coefficientExtension_commRing_aux R A n d


#print axioms projectiveTwist_coefficientExtension_commRing

/-- Identify the pullback of the degree twist along the projective coefficient map.
Source: Stacks Project, §30.8 (01XS), checked against source. -/
theorem projectiveTwist_coefficientExtension (R A : Type) [Field R] [Field A] [Algebra R A]
    (n d : ℕ) :
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map R A n)).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d) ≅ (ProjSpace.twistingSheaf A n).tensorPow d) :=
  ProjectiveFiniteCoefficientsProofs.projectiveTwist_coefficientExtension_aux R A n d


#print axioms projectiveTwist_coefficientExtension

end HodgeLean.Foundations.Library.Hilbert
