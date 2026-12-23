module

public import HodgeLean.Foundations.Library.Hilbert.EquationGeneration
public import HodgeLean.Foundations.Library.Hilbert.LineCohomology
public import HodgeLean.Foundations.Library.Hilbert.NextToTop

@[expose] public section

/-! # The native multiplication theorem on the projective line -/

noncomputable section
open ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: vanishing of H¹ in twist t gives surjective coordinate multiplication
from global sections in twist t+1 to those in twist t+2 on the projective line.
The two-coordinate Koszul kernel is solved on the overlap, then its Čech
one-cochain is removed using the assumed H¹ vanishing.
Source: Nitsure, Construction of Hilbert and Quot Schemes, Lemma 2.1(a);
Hartshorne, Algebraic Geometry, III.5, the regularity multiplication argument. -/
theorem line_global_multiplication (D : GradedModule ℂ 1) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) 1)] :
    Function.Surjective (globalCoordinateSum D (t + 1)) := by
  intro a
  obtain ⟨b, hb, hsum⟩ := closed_coordinate_lift_below_top D t a.1 a.2
  refine ⟨fun j => ⟨b j, hb j⟩, ?_⟩
  apply Subtype.ext
  change (∑ j, GradedModule.Hom.cochainMap (coordinateTwistHom D (t + 1) j) 0
    (b j)) = a.1
  exact hsum

/-- Checked: the H¹ regularity vanishing at m-1 implies surjective global
multiplication in every natural degree at least m on the projective line.
Source: Nitsure Lemma 2.1(a),(b), specialized to projective dimension one. -/
theorem line_regularity_global_multiplication (D : GradedModule ℂ 1) (m : ℕ)
    (hreg : Subsingleton (GradedModule.H (D.shift ((m : ℤ) - 1)) 1)) :
    ∀ d : ℕ, m ≤ d → Function.Surjective (globalCoordinateSum D (d : ℤ)) := by
  haveI := hreg
  intro d hd
  haveI := line_H1_vanishing_above D ((m : ℤ) - 1) ((d : ℤ) - 1) (by omega)
  have h := line_global_multiplication D ((d : ℤ) - 1)
  exact Eq.mp (congrArg (fun u : ℤ => Function.Surjective (globalCoordinateSum D u))
    (sub_add_cancel (d : ℤ) 1)) h

/-- Checked: for a saturated homogeneous ideal on the projective line,
H¹(I(m-1)) = 0 suffices for generation in degrees at most m. This independent
statement uses only the established native multiplication and equation comparisons.
Source: Nitsure Lemma 2.1(a),(b), projective dimension one. -/
theorem line_ideal_generation_of_H1
    (I : Ideal (MvPolynomial (Fin 2) ℂ))
    (hhom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (m : ℕ)
    (hreg : Subsingleton (GradedModule.H ((idealCechModule 1 I).shift ((m : ℤ) - 1)) 1)) :
    I = Ideal.span {a | a ∈ I ∧ ∃ d ≤ m, a.IsHomogeneous d} := by
  apply generation_of_successive_equation_mul 1 I hhom m
  intro d hd
  apply equation_mul_of_global_surjective 1 I hsat d (by omega)
  exact line_regularity_global_multiplication (idealCechModule 1 I) m hreg d hd

#print axioms line_ideal_generation_of_H1

#print axioms line_regularity_global_multiplication

#print axioms line_global_multiplication

end HodgeLean.Foundations.Library.Hilbert
