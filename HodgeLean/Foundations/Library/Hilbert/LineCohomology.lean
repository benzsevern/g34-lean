module

public import HodgeLean.Foundations.Library.Hilbert.TopCohomology

@[expose] public section

/-! # H¹ persistence on the projective line -/

noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: coordinate multiplication surjects on top Čech cohomology on the
projective line. Every top cochain is a cocycle, and the unique double intersection
inverts that coordinate, so its representative can be divided before quotienting.
Source: Hartshorne III.5; Nitsure Lemma 2.1(b), the projective-line vanishing step. -/
theorem line_coordinate_H1_surjective (D : GradedModule ℂ 1) (t : ℤ) (i : Fin 2) :
    Function.Surjective (GradedModule.Hom.HMap (coordinateTwistHom D t i) 1) :=
  top_coordinate_cohomology_surjective D t i

/-- Checked: H¹ vanishing on the projective line propagates to the next twist.
Source: Hartshorne III.5; Nitsure Lemma 2.1(b). -/
theorem line_H1_vanishing_succ (D : GradedModule ℂ 1) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) 1)] :
    Subsingleton (GradedModule.H (D.shift (t + 1)) 1) :=
  top_cohomology_vanishing_succ D t

/-- Checked: on the projective line, vanishing at one integer twist persists
through all greater integer twists, by coordinate multiplication.
Source: Nitsure Lemma 2.1(b); Hartshorne III.5. -/
theorem line_H1_vanishing_above (D : GradedModule ℂ 1) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) 1)] :
    ∀ u : ℤ, t ≤ u → Subsingleton (GradedModule.H (D.shift u) 1) :=
  top_cohomology_vanishing_above D t

/-- Checked: when H¹ vanishes on the projective line, every one-cochain is
an actual zero-cochain boundary. The next cochain space is zero for the two-chart cover.
Source: Hartshorne III.5, the Čech computation on the standard projective-line cover. -/
theorem line_one_cochain_boundary (D : GradedModule ℂ 1) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) 1)]
    (z : GradedModule.cochain (D.shift t) 1) :
    ∃ w : GradedModule.cochain (D.shift t) 0, GradedModule.d (D.shift t) 0 w = z :=
  top_cochain_boundary D t z

#print axioms line_one_cochain_boundary

#print axioms line_coordinate_H1_surjective
#print axioms line_H1_vanishing_succ
#print axioms line_H1_vanishing_above

end HodgeLean.Foundations.Library.Hilbert
