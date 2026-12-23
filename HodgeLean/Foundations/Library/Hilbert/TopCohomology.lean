module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateLocalization

@[expose] public section

/-! # Top cohomology persistence in every positive projective dimension -/

noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: coordinate multiplication surjects on top Čech cohomology in every
positive projective dimension. Every top cochain is a cocycle, and the unique full intersection
inverts that coordinate, so its representative can be divided before quotienting.
Source: Hartshorne III.5; Nitsure Lemma 2.1(b), the top-degree vanishing step. -/
theorem top_coordinate_cohomology_surjective {n : ℕ} (D : GradedModule ℂ (n + 1)) (t : ℤ) (i : Fin (n + 2)) :
    Function.Surjective (GradedModule.Hom.HMap (coordinateTwistHom D t i) (n + 1)) := by
  have hfull : ∀ s : Idx (n + 1) (n + 1), i ∈ Idx.img (n + 1) s := by
    intro s
    rw [Twist.eq_sfull s, Twist.img_sfull]
    exact Finset.mem_univ i
  letI : IsEmpty (Idx (n + 1) (n + 2)) := Idx.isEmpty_of_lt (n + 1) (by omega)
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    choose y hy using fun s : Idx (n + 1) (n + 1) =>
      coordinateTwist_sec_surjective D t i (hfull s) (z.1 s)
    have hyker : y ∈ LinearMap.ker (GradedModule.d (D.shift t) (n + 1)) := by
      apply LinearMap.mem_ker.mpr
      exact Subsingleton.elim _ _
    let yz : LinearMap.ker (GradedModule.d (D.shift t) (n + 1)) := ⟨y, hyker⟩
    refine ⟨Submodule.Quotient.mk yz, ?_⟩
    change Submodule.Quotient.mk
      (GradedModule.Hom.cochainMapKer (coordinateTwistHom D t i) (n + 1) yz) =
        Submodule.Quotient.mk z
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext s
    exact hy s

/-- Checked: top cohomology vanishing in positive projective dimension propagates to the next twist.
Source: Hartshorne III.5; Nitsure Lemma 2.1(b). -/
theorem top_cohomology_vanishing_succ {n : ℕ} (D : GradedModule ℂ (n + 1)) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) (n + 1))] :
    Subsingleton (GradedModule.H (D.shift (t + 1)) (n + 1)) :=
  (top_coordinate_cohomology_surjective D t 0).subsingleton

/-- Checked: in positive projective dimension, vanishing at one integer twist persists
through all greater integer twists, by coordinate multiplication.
Source: Nitsure Lemma 2.1(b); Hartshorne III.5. -/
theorem top_cohomology_vanishing_above {n : ℕ} (D : GradedModule ℂ (n + 1)) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) (n + 1))] :
    ∀ u : ℤ, t ≤ u → Subsingleton (GradedModule.H (D.shift u) (n + 1)) := by
  have hp : ∀ k : ℕ, Subsingleton (GradedModule.H (D.shift (t + k)) (n + 1)) := by
    intro k
    induction k with
    | zero => simpa only [Nat.cast_zero, add_zero] using
        (inferInstance : Subsingleton (GradedModule.H (D.shift t) (n + 1)))
    | succ k ih =>
      haveI := ih
      have h := top_cohomology_vanishing_succ D (t + k)
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h
  intro u hu
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u - t by omega)
  have h := hp k
  convert h using 1 <;> congr 2 <;> omega

/-- Checked: when top cohomology vanishes in positive projective dimension, every top cochain is
an actual boundary in the preceding degree. The next cochain space is zero above the dimension of the standard cover.
Source: Hartshorne III.5, the Čech computation on the standard projective cover. -/
theorem top_cochain_boundary {n : ℕ} (D : GradedModule ℂ (n + 1)) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) (n + 1))]
    (z : GradedModule.cochain (D.shift t) (n + 1)) :
    ∃ w : GradedModule.cochain (D.shift t) n, GradedModule.d (D.shift t) n w = z := by
  letI : IsEmpty (Idx (n + 1) (n + 2)) := Idx.isEmpty_of_lt (n + 1) (by omega)
  have hz : z ∈ LinearMap.ker (GradedModule.d (D.shift t) (n + 1)) :=
    LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  have hsub : Subsingleton (GradedModule.H (D.shift t) (n + 1)) := inferInstance
  have hq : (Submodule.Quotient.mk ⟨z, hz⟩ : GradedModule.H (D.shift t) (n + 1)) = 0 :=
    hsub.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp hq

#print axioms top_cochain_boundary

#print axioms top_coordinate_cohomology_surjective
#print axioms top_cohomology_vanishing_succ
#print axioms top_cohomology_vanishing_above

end HodgeLean.Foundations.Library.Hilbert
